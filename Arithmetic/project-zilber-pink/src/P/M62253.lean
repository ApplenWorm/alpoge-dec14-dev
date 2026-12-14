import P.M66877
import P.M52667
import P.M68341
import P.M29533
import P.M32523

set_option autoImplicit false
noncomputable section
namespace w399838.B.w529675.w297251
open Set Pointwise
theorem v749107 {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : w297251 Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = w557745 Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, w508236 C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.w484959 k) ▸ l⟩, (m.2 V (q.c.w484959 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.w091031 (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.w488808 c).2, w919389 (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.w996693 s (q.c.w484959 c) d
  refine e'.trans ((q.w609940 (q.t μ m') (q.c.w484959 c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end w399838.B.w529675.w297251

namespace w399838.F
open w581521 w581521.v568754 Matrix MvPolynomial w399838.B.w529675 Pointwise
open w299695 (w981314 w042895)
def w235611 : Prop := w911354 fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.w387038 M k (θ' · i)) →
  w230701 D θ 𝔉 c → w230701 D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : w581521.F.w249175) {D : w063846} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (w295602 D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : v185394 D.L D.y₀ (D.w499190 M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.w499190 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => v905798 lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨v905798 lv (mul_mem (inv_mem (t1 a ⟨γ, w648609 lv u, e⟩)) (w648609 lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, w648609 lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : w640954) (ho : w444342)
include fr ho
theorem w942221 (w603763 : w812411) (B : D.Base M θ 𝒯) (h : v468098 D.L D.y₀ (D.w499190 M) δ V) : w981314 D.X θ Set.univ δ V := by
  have le : D.w499190 M ≤ D.w499190 1 := fun _ u => w648609 lv (v905798 lv u)
  obtain ⟨d, d0, w287158, up, -⟩ := w558391.w622782 lv fr ho le
  obtain ⟨k, w450000, w338389⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, w042895 Set.univ δ P ∧ ∀ y F, w012146 D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (w338389 j (φ ^ k)).1 ⟨(w457948 D).pow_mem ((w603763 D _ le).1 ⟨j, b⟩) k, w540123 b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff w450000.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (w287158 y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem v037707 (ch : w832119) (nu : w181703) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.w387038 M k (θ · i))
    (h : w981314 D.X θ Set.univ δ V) : v468098 D.L D.y₀ (D.w499190 M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, w287158, -, w807418⟩ := w558391.w622782 lv fr ho (Γ := D.w499190 M) fun _ u => w648609 lv (v905798 lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), w232148 D.L D.y₀ (D.w499190 M) j f) ∧ ∀ y F, w012146 D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : w403676 D (D.w499190 M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (v089970 γ y) = D.w825404 (w964983.v930430 D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, w228282.w145791 p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := w807418 _ _ ((w457948 D).mul_mem (w755863 fun i _ => B.w499379 i) (w271985 B.w499379 P)).1 la
      (w558391.w013419 lv ch nu M0 B v (w271985 B.w499379 P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.w344779 y u
  obtain ⟨F, x⟩ := w287158 y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem w038708 (w475049 : w810138.F.v952115) (w959335 : w288750) (ch : w832119) (nu : w181703) (w603763 : w812411) (w357546 : w846000) (w131407 : w399838.B.w645653) (w962180 : w399838.B.w564513) : w235611 := by
  intro D M κ' _ θ' w942810 M0 w654583 B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u w778853 hS lt
  classical
  have le : D.w499190 M ≤ D.w499190 1 := fun _ u => w648609 lv (v905798 lv u)
  obtain ⟨T, t, q⟩ := w020806 lv w357546 w131407 w962180 (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨v905798 lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 w654583).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (w225675 lv)
  rw [show v556251 D.L D.y₀ (D.w499190 M) = w810138.F.v556251 D.X (w810138.F.w357546 θ') from funext fun W => propext
    ((w357546 D _ le W).trans (((w603763 D _ le).2.1 W).trans (w959335 D M _ _ _ M0 w654583 B' W).symm))] at q
  let := w845128 D.n
  have w392221 := v037707 lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.v749107 (B := A) w392221 (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, w223984, y2, rfl, w501625, w822701, w372155⟩ := h _ e _ e0 (w942221 lv fr ho w603763 B (pt p₀ m₀).1) X _ u w778853
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, w247127, w187560, w850106⟩ := w581521.w747705.M.v954721 w475049 B' w223984
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, w223984, y2, rfl, w501625, w822701, fun s o =>
    ⟨(pt _ m).2.2 W w247127 (w187560 0 (Metric.mem_ball_self one_pos)) (w850106 _ (q.v337716 (q.c'.w484959 (pt _ m).1)) fun s o => (w372155 s o).1) (w187560 s o), (w372155 s o).2⟩⟩

end w399838.F
