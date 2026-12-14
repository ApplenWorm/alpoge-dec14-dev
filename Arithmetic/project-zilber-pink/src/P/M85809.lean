import P.M13361
import P.M21989
import P.M70851
import P.M46554

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix w581521 Filter Topology w175273.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : w481439)
include a
section
open w810138 (w300491 w467740 w773707 v886128 v354052)
open w228282
variable {K : Set (w300491 (g + r))} (s : K ⊆ w982834 g r) (k : IsCompact K)
include s k
theorem w093424 (N : ℕ) : {𝔨 | w117227 𝔨 N ∧ ∃ T ∈ K, w668408 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.w079256 g).2.2.2.1 (v918804 '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.w269173 g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | w117227 𝔨 N ∧ ∃ T ∈ K, w668408 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ w472162 using fun γ => w556393.w305471 a.G.f.w586532 a.l.w057649 a.l.w051665 a.l.w176739 γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => w472162 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | w773707 (v886128 (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h w395336 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := w648601 a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := w120770 a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem w053236 {𝔩 : w810138.Lie (g + r)} {T : w300491 (g + r)} (n : w496948 𝔩 T) :
    {Z | (∃ γ, w419489 γ ∧ Z = w810138.v089970 γ.1 '' v460018 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨w747348, w583709, -, w462446⟩ := a.l.w055765 g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.w556812 g r).2.1
  have m := (q T n.1).1.w682124 a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := w462446 _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.w269173 _ _).1 𝔥
  have h' : ∀ X ∈ v460018 𝔩 T, w668408 𝔥 (w228578 T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.w784722.1 (w208748 le T u), u⟩
  refine ((w093424 a (K := w228578 T '' K) (Set.image_subset_iff.2 fun X u => (w747348 T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | w668408 𝔪 (w228578 T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := w583709 1 γ (fun _ => one_mulVec _) u
  simp only [v834731] at d'
  obtain ⟨𝔪, e⟩ := w648601 a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := w120770 a.G a.l d e
  have w : ∀ X ∈ w810138.v089970 γ.1 '' v460018 𝔩 T, w668408 𝔪 (w228578 T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (w529582 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).w784722.2 u)
  obtain ⟨T₁, T₂, rfl, w630743, w367541, w030712⟩ := (h _).1 (i.w784722.1 j)
  rw [d' _ w630743.1 _ w367541.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, w030712, rfl⟩
end
open w892357
theorem w156987 (B : w892357 g) : ContinuousOn B.v687841 (B.X r) := by
  obtain ⟨b, -, s⟩ := w234091.w236753.w326895 B.w979631
  obtain ⟨l, hl⟩ := (w234091.w236753.v153280 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.tov574918.w843041)
  refine (w234091.w544874.w900012 ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.w079153 g).2.2.1.comp (f := fun z : B.P r => w228282.v918804 z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.w040329 (w228282.v918804 z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem w423515 (y : w037870) (t : w432984) : w390167 := fun g r B M l x _ n K s k => by
  have c := (w156987 a B).mono s
  refine ⟨((w053236 a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.v687841 z ∈ Z'}) ((y.w409841 _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => w105584 (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := w228282.w822929 a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : w063846) γ, γ ∈ D.w499190 1 ↔ w581521.w323984 D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have w694113 := (i _ _).1 (mul_mem ((i _ _).2 ((w234091.w544874.w825361 B.w938532 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : w295602 n ℝ), v089970 1 u = u := fun u => (congrArg (· *ᵥ u) w581521.L.w533388).trans (one_mulVec u)
    have mu : ∀ γ δ (u : w295602 B.E.n ℝ), v089970 (γ * δ) u = v089970 γ (v089970 δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (w581521.L.w283727 γ δ)).trans (mulVec_mulVec _ _ _).symm
    have w033666 : ∀ z ∈ B.X r, B.v687841 (v481252 γ δ z) = v089970 (w234091.w544874.v908891 B.e 1 δ * η) (B.v687841 z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((w234091.w544874.w055416 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize w234091.w544874.v908891 B.e 1 δ * η = η at w694113 w033666
    have j : ∀ z ∈ v481252 γ δ '' v460018 l x, z.1 ∈ w810138.v089970 γ.1 '' w228282.v460018 l.1 x.1 ∧ B.v687841 z ∈ v089970 η '' B.E.v460018 l.2 (B.v687841 x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (w033666 z (w579889 m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, w694113, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.w938532.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (w694113.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : v481252 γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (v089970 η⁻¹) (e'.trans (w033666 _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (w228282.v460018 l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.v687841 x))).preimage_isClosed_of_isClosed k.isClosed (w398963 l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.w077218 g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, w105584 (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end w175273.w129794
