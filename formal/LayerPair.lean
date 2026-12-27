import RadialSection

/-!
# Contacts, distinctness and boundary traces for the four layer choices

The first bit records reflection in the mirror. The second bit selects
the inner layer. The outer layer alone reaches the prescribed surface.
-/
namespace PolyHex.Reflection
open Set
noncomputable section

variable {ι : Type*} (P : Supports ι) {G H : Set Point}

def layer (b : Bool) (G : Set Point) : Set Point :=
  if b then layerB P G else layerA P G

def sideLayer (m b : Bool) (G : Set Point) : Set Point :=
  if m then mirror '' layer P b G else layer P b G

theorem layer_upper (sg : G ⊆ surface P) (b : Bool) :
    ∀ z ∈ layer P b G, 0 ≤ z.2 := by
  cases b
  · exact layerA_upper P sg
  · exact layerB_upper P sg

theorem layer_positive (sg : G ⊆ surface P) (ne : G.Nonempty) (b : Bool) :
    ∃ z ∈ layer P b G, 0 < z.2 := by
  cases b
  · exact layerA_positive P sg ne
  · exact layerB_positive P sg ne

theorem upper_inter_boundary (up : ∀ z ∈ G, 0 ≤ z.2) :
    G ∩ (surface P ∪ mirror '' surface P) = G ∩ surface P := by
  rw [inter_union_distrib_left,upper_mirror_inter up (fun _ h => h.1.1)]
  exact union_eq_self_of_subset_right inter_subset_left

theorem mirror_inter_boundary (G : Set Point) :
    mirror '' G ∩ (surface P ∪ mirror '' surface P) =
      mirror '' (G ∩ (surface P ∪ mirror '' surface P)) := by
  have invol : (fun v => mirror (mirror v)) = id := by
    funext v
    simp [mirror]
  rw [image_inter (show Function.Injective mirror from flip.injective),
    image_union,image_image,invol,image_id,union_comm]

variable [Fintype ι] [Nonempty ι]

theorem layer_inter_extreme (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ H)) (b d : Bool) :
    IsExtreme ℝ (layer P b G) (layer P b G ∩ layer P d H) := by
  cases b <;> cases d
  · exact layerA_contact P sg sh cv ex
  · exact layerA_cross P sg sh cv ex
  · exact layerB_cross P sg sh cv ex
  · exact layerB_contact P sg sh cv ex

theorem sideLayer_inter_extreme (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ H)) (m b k d : Bool) :
    IsExtreme ℝ (sideLayer P m b G) (sideLayer P m b G ∩ sideLayer P k d H) := by
  have base := layer_inter_extreme P sg sh cv ex b d
  cases m <;> cases k
  · exact base
  · exact upper_mirror_extreme (layer_upper P sg b) (layer_upper P sh d) base
  · exact mirror_upper_extreme (layer_upper P sg b) (layer_upper P sh d) base
  · exact mirror_mirror_extreme base

theorem layer_eq_iff (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (ne : G.Nonempty) (ne' : H.Nonempty) (b d : Bool) :
    layer P b G = layer P d H ↔ b = d ∧ G = H := by
  constructor
  · intro eq
    cases b <;> cases d
    · exact ⟨rfl,(layerA_inj P sg sh).mp eq⟩
    · exact (layerA_ne_B P sg sh ne eq).elim
    · exact (layerA_ne_B P sh sg ne' eq.symm).elim
    · exact ⟨rfl,(layerB_inj P sg sh).mp eq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem sideLayer_eq_iff (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (ne : G.Nonempty) (ne' : H.Nonempty) (m b k d : Bool) :
    sideLayer P m b G = sideLayer P k d H ↔ m = k ∧ b = d ∧ G = H := by
  constructor
  · intro eq
    have same : m = k := by
      cases m <;> cases k
      · rfl
      · exact (positive_ne_mirror (layer_positive P sg ne b) (layer_upper P sh d) eq).elim
      · exact (positive_ne_mirror (layer_positive P sh ne' d) (layer_upper P sg b) eq.symm).elim
      · rfl
    subst k
    refine ⟨rfl,(layer_eq_iff P sg sh ne ne' b d).mp ?_⟩
    cases m
    · exact eq
    · exact mirror_image_inj.mp eq
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem layerA_surface (sg : G ⊆ surface P) : layerA P G ∩ surface P = G := by
  ext v
  exact ⟨fun h => (layerA_recover P sg h.2).mp h.1,
    fun h => ⟨(layerA_recover P sg (sg h)).mpr h,sg h⟩⟩

theorem layerB_surface (sg : G ⊆ surface P) : layerB P G ∩ surface P = ∅ := by
  ext v
  simp only [mem_empty_iff_false,iff_false]
  exact fun h => surface_not_layerB P sg h.2 h.1

theorem layer_boundary (sg : G ⊆ surface P) (b : Bool) :
    layer P b G ∩ (surface P ∪ mirror '' surface P) = if b then ∅ else G := by
  rw [upper_inter_boundary P (layer_upper P sg b)]
  cases b
  · exact layerA_surface P sg
  · exact layerB_surface P sg

theorem sideLayer_boundary (sg : G ⊆ surface P) (m b : Bool) :
    sideLayer P m b G ∩ (surface P ∪ mirror '' surface P) =
      if b then ∅ else if m then mirror '' G else G := by
  cases m
  · exact layer_boundary P sg b
  · change mirror '' layer P b G ∩ (surface P ∪ mirror '' surface P) =
      if b then ∅ else mirror '' G
    rw [mirror_inter_boundary P,layer_boundary P sg b]
    cases b <;> simp

#print axioms layer
#print axioms sideLayer
#print axioms layer_upper
#print axioms layer_positive
#print axioms upper_inter_boundary
#print axioms mirror_inter_boundary
#print axioms layer_inter_extreme
#print axioms sideLayer_inter_extreme
#print axioms layer_eq_iff
#print axioms sideLayer_eq_iff
#print axioms layerA_surface
#print axioms layerB_surface
#print axioms layer_boundary
#print axioms sideLayer_boundary

end
end PolyHex.Reflection
