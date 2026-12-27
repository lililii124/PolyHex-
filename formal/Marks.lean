import Std

/-!
  Transport of marks and aperture phases along a selected path (§§3–5).
  Each triangle has its own numbering of its three vertices. The two label
  functions of a step use the same tetrahedron's chart. Consecutive steps
  share a triangle numbering, but may use different charts for its labels.
-/

namespace PolyHex.Marks

abbrev Vertex := Fin 3
abbrev Corner := Fin 4

/-- Injectivity suffices for the restriction to two possible initial marks. -/
structure Step where
  forward : Vertex → Vertex
  injective : ∀ a b, forward a = forward b → a = b
  incoming : Vertex → Bool
  outgoing : Vertex → Bool

def endpoint : List Step → Vertex → Vertex
  | [], a => a
  | d :: ds, a => endpoint ds (d.forward a)

theorem endpoint_injective (ds : List Step) (a b : Vertex)
    (h : endpoint ds a = endpoint ds b) : a = b := by
  induction ds generalizing a b with
  | nil => exact h
  | cons d ds ih => exact d.injective a b (ih _ _ h)

private theorem three {P : Vertex → Prop}
    (a : P ⟨0, by decide⟩) (b : P ⟨1, by decide⟩) (c : P ⟨2, by decide⟩) :
    ∀ i, P i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨n+3, h⟩ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) h)

private def first (v : Vertex) : Vertex :=
  if v.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def second (v : Vertex) : Vertex :=
  if v.val = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩

private theorem candidates : ∀ v, first v ≠ v ∧ second v ≠ v ∧ first v ≠ second v := by
  apply three <;> decide

/-- The two inputs are the forbidden (non-base) vertices of the end triangles. -/
def pick (ds : List Step) (u v : Vertex) : Vertex :=
  if endpoint ds (first u) = v then second u else first u

theorem pick_allowed (ds : List Step) (u v : Vertex) :
    pick ds u v ≠ u ∧ endpoint ds (pick ds u v) ≠ v := by
  obtain ⟨ha, hb, hab⟩ := candidates u
  unfold pick
  split
  next h => exact ⟨hb, fun k => hab (endpoint_injective ds _ _ (h.trans k.symm))⟩
  next h => exact ⟨ha, h⟩

def oddCorner (j : Corner) : Bool := decide (j.val % 2 = 1)

def reverseCorner (j : Corner) : Corner :=
  ⟨(4 - j.val) % 4, Nat.mod_lt _ (by decide)⟩

def turn (δ : Bool) (i : Corner) : Corner :=
  if δ then ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ else i

private theorem four {P : Corner → Prop}
    (a : P ⟨0, by decide⟩) (b : P ⟨1, by decide⟩)
    (c : P ⟨2, by decide⟩) (d : P ⟨3, by decide⟩) : ∀ i, P i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨n+4, h⟩ => False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 n) h)

def aperture (a δ : Bool) (j : Corner) : Bool := a ^^ δ ^^ oddCorner j

theorem reversal (a δ : Bool) : ∀ j, aperture a δ (reverseCorner j) = aperture a δ j := by
  apply four <;> rfl

/-- At either pyramid, choose the offset ε equal to the phase δ. -/
theorem cap_matches (a δ : Bool) : ∀ i, aperture a δ (turn δ i) = (a ^^ oddCorner i) := by
  cases a <;> cases δ <;> apply four <;> rfl

theorem change_chart (a δ flip : Bool) (j : Corner) :
    aperture (a ^^ flip) δ j = (aperture a δ j ^^ flip) := by
  unfold aperture
  exact (by decide : ∀ x y z t : Bool, (x ^^ t ^^ y ^^ z) = (x ^^ y ^^ z ^^ t))
    a δ (oddCorner j) flip

theorem edge_unchanged : ∀ a b flip : Bool, ((a ^^ flip) ^^ (b ^^ flip)) = (a ^^ b) := by
  decide

structure State where
  mark : Vertex
  phase : Bool
  deriving Repr

def advance (d : Step) (s : State) : State :=
  let b := d.forward s.mark
  ⟨b, s.phase ^^ (d.incoming s.mark ^^ d.outgoing b)⟩

theorem fixed_label (d : Step) (s : State)
    (h : d.incoming s.mark = d.outgoing (d.forward s.mark)) :
    (advance d s).phase = s.phase := by
  change (s.phase ^^ (d.incoming s.mark ^^ d.outgoing (d.forward s.mark))) = s.phase
  rw [h]
  exact (by decide : ∀ x y : Bool, (x ^^ (y ^^ y)) = x) _ _

/-- Test the actual column labels in each tetrahedron independently of the update rule. -/
def Columns (d : Step) (s t : State) : Prop :=
  ∀ j, aperture (d.incoming s.mark) s.phase j = aperture (d.outgoing t.mark) t.phase j

theorem column_step (d : Step) (s : State) : Columns d s (advance d s) := by
  intro j
  exact (by decide : ∀ x y δ p : Bool, (x ^^ δ ^^ p) = (y ^^ (δ ^^ (x ^^ y)) ^^ p))
    (d.incoming s.mark) (d.outgoing (d.forward s.mark)) s.phase (oddCorner j)

def finish : List Step → State → State
  | [], s => s
  | d :: ds, s => finish ds (advance d s)

/-- One entry for each triangle after the initial triangle. -/
def moves : List Step → State → List State
  | [], _ => []
  | d :: ds, s => advance d s :: moves ds (advance d s)

/-- At an interior triangle the same state serves both adjacent tetrahedra. -/
inductive Coherent : List Step → State → List State → State → Prop
  | stop (s : State) : Coherent [] s [] s
  | step {d ds s t rest last} :
      t.mark = d.forward s.mark → Columns d s t → Coherent ds t rest last →
      Coherent (d :: ds) s (t :: rest) last

theorem finish_mark (ds : List Step) (s : State) :
    (finish ds s).mark = endpoint ds s.mark := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (advance d s)

theorem moves_coherent (ds : List Step) (s : State) :
    Coherent ds s (moves ds s) (finish ds s) := by
  induction ds generalizing s with
  | nil => exact .stop s
  | cons d ds ih => exact .step rfl (column_step d s) (ih (advance d s))

theorem moves_length (ds : List Step) (s : State) :
    (moves ds s).length = ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact congrArg Nat.succ (ih (advance d s))

def initial (ds : List Step) (u v : Vertex) : State := ⟨pick ds u v, false⟩

/-- Executable witnesses include the zero-step case. The final cap uses the
    computed phase as its offset, for either possible choice of local chart. -/
theorem marked_path (ds : List Step) (u v : Vertex) :
    let s := initial ds u v
    let t := finish ds s
    s.mark ≠ u ∧ s.phase = false ∧ t.mark ≠ v ∧
    Coherent ds s (moves ds s) t ∧ (moves ds s).length = ds.length ∧
    ∀ a i, aperture a t.phase (turn t.phase i) = (a ^^ oddCorner i) := by
  obtain ⟨h₀, h₁⟩ := pick_allowed ds u v
  exact ⟨h₀, rfl, fun h => h₁ ((finish_mark ds (initial ds u v)).symm.trans h),
    moves_coherent ds _, moves_length ds _, fun a => cap_matches a _⟩

#print axioms endpoint_injective
#print axioms pick_allowed
#print axioms reversal
#print axioms cap_matches
#print axioms change_chart
#print axioms edge_unchanged
#print axioms fixed_label
#print axioms column_step
#print axioms finish_mark
#print axioms moves_coherent
#print axioms moves_length
#print axioms marked_path

end PolyHex.Marks
