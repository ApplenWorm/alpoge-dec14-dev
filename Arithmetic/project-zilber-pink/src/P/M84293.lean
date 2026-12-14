import P.M72960
import P.M94744
import P.M64142
import P.M57049

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.K
open Matrix Complex Filter Topology Polynomial Lagrange
open w581521.L (w656176 w283727)
open w964983 (w379299 w731612 v930430)
open w964983.P (w902096 w887782 v207317 w733844 w963817 w893910)
open v783488 (w122178)
open v783488.w851393 (w206181)
variable {D : w063846} {f : w585939 D} {y : w295602 D.n ℝ} {k M : ℕ} {γ : w473129 D.n}

theorem v081207 {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) {n} (h : n ≤ s.card) :
    (∏ i ∈ s, (X - C (t * x i))).coeff n = t ^ (s.card - n) * (∏ i ∈ s, (X - C (x i))).coeff n := by
  have : ∀ x : ι → ℂ, (∏ i ∈ s, (X - C (x i))).coeff n = (-1) ^ (s.card - n) * (s.1.map x).esymm (s.card - n) := fun x => by
    have := Multiset.prod_X_sub_C_coeff (s.1.map x) (k := n) (h.trans_eq (Multiset.card_map _ _).symm)
    rwa [Multiset.map_map, Multiset.card_map] at this
  rw [this, this, mul_left_comm, ← smul_eq_mul (t ^ _), Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

theorem w318352 {d : ℕ} {a : Fin d → ℂ} {z : ℂ} (h : z ^ d + ∑ i, a i * z ^ (i : ℕ) = 0) (o : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ i, ‖a i‖ := by
  obtain _ | d := d
  · simp at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le o) d)
  rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_right₀ o i.is_le)) (norm_nonneg _))

theorem w029398 {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w387038 M k (θ · i)) {P : MvPolynomial κ ℂ} {m}
    (p : P.IsHomogeneous m) : D.w387038 M (k * m) fun y => MvPolynomial.eval (θ y) P :=
  ⟨w887782 (MvPolynomial.eval₂_mem (f := algebraMap ℂ _) (s := w902096 D) (p := P) (fun _ _ => algebraMap_mem _ _)
    fun i => (h i).1) fun y _ => (w964983.v715206.w385876 (fun i y => θ y i) P y).symm, fun γ a y hy =>
    (congrArg (MvPolynomial.eval · P) (funext fun i => ((h i).2 γ a y hy).trans (mul_comm _ _))).trans
      ((w964983.v715206.v526583 _ _ p).trans (by rw [mul_comm, pow_mul]; rfl))⟩

theorem sc' {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) (n) :
    (nodal s fun i => t * x i).coeff n = t ^ (s.card - n) * (nodal s x).coeff n := (le_or_gt n s.card).elim (v081207 s x t)
  fun h => by rw [coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h), mul_zero]

theorem w891608 {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ) (i : ι) {a b} (p : u i = a) (q : v i = b) :
    a * (nodal Finset.univ v).derivative.eval b = (∑ β, C (u β) * nodal (Finset.univ.erase β) v).eval b := by
  rw [← p, ← q, eval_finsetSum, Finset.sum_eq_single i (fun β _ n => by
    rw [eval_mul, eval_nodal_at_node (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩), mul_zero]) (by simp),
    eval_mul, eval_C, eval_nodal_derivative_eval_node_eq (Finset.mem_univ _)]

theorem v718188 {G T : Type} [Group G] (Λ : Subgroup G) (φ : G → T) (w379032 : (φ '' Λ).Finite)
    (h : ∀ a b, ∀ c ∈ Λ, φ a = φ b → φ (a * c) = φ (b * c)) : ∃ Γ ≤ Λ, ∃ 𝒪 : Finset G, 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ Λ) ∧
      (∀ γ ∈ Λ, ∃ β ∈ 𝒪, γ * β⁻¹ ∈ Γ) ∧ (∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) ∧ ∀ γ ∈ Γ, φ γ = φ 1 := by
  choose! g g1 g2 w731638 using show ∀ t ∈ φ '' Λ, ∃ β ∈ Λ, φ β = t ∧ (t = φ 1 → β = 1) from fun t ⟨a, b, c⟩ =>
    (em (t = φ 1)).elim (fun e => ⟨1, one_mem _, e.symm, fun _ => rfl⟩) fun n => ⟨a, b, c, (n · |>.elim)⟩
  obtain ⟨𝒪, o⟩ := (w379032.image g).exists_finset_coe
  refine ⟨⟨⟨⟨{γ | γ ∈ Λ ∧ φ γ = φ 1}, fun a b => ⟨mul_mem a.1 b.1, (h _ _ _ b.1 a.2).trans (by rw [one_mul, b.2])⟩⟩,
    one_mem _, rfl⟩, fun a => ⟨inv_mem a.1, by simpa using (h _ _ _ (inv_mem a.1) a.2).symm⟩⟩, fun _ a => a.1, 𝒪,
    o.ge ⟨_, ⟨1, one_mem _, rfl⟩, w731638 _ ⟨1, one_mem _, rfl⟩ rfl⟩, fun β b => (o.le b).elim fun t a => a.2 ▸ g1 t a.1,
    fun γ a => ⟨_, o.ge ⟨_, ⟨γ, a, rfl⟩, rfl⟩, mul_mem a (inv_mem (g1 _ ⟨γ, a, rfl⟩)), (h _ _ _ (inv_mem (g1 _ ⟨γ, a, rfl⟩))
      (g2 _ ⟨γ, a, rfl⟩).symm).trans (by rw [mul_inv_cancel])⟩, fun a p b q e => ?_, fun _ a => a.2⟩
  obtain ⟨t, p', rfl⟩ := o.le p
  obtain ⟨t', q', rfl⟩ := o.le q
  have := h _ _ _ (g1 _ q') e.2
  rw [inv_mul_cancel_right, one_mul, g2 _ p', g2 _ q'] at this
  rw [this]

theorem w615984 {κ : Type} {P : MvPolynomial κ ℂ} {m} (p : P.IsHomogeneous m) (s : ℂ) (v) :
    MvPolynomial.eval (s • v) P = s ^ m * MvPolynomial.eval v P := ((congrArg (MvPolynomial.eval · P)
  (funext fun _ => mul_comm _ _)).trans (w964983.v715206.v526583 v s p)).trans (mul_comm _ _)

def ev (x : w295602 D.n ℝ) : w902096 D →+* ℂ := (Pi.evalRingHom _ x).comp (w902096 D).val.toRingHom

theorem lift {r} {θ : w295602 D.n ℝ → Fin r → ℂ} (b : w053045 3 k θ) (p : (w902096 D)[X]) (e : ℕ → ℕ) (h : ∀ n, ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X,
    (p.map (ev (v089970 γ y))).coeff n = (D.w825404 (v930430 D γ) y ^ k) ^ e n * (p.map (ev y)).coeff n) :
    ∃ P : (MvPolynomial (Fin r) ℂ)[X], ∀ s, ∀ x ∈ D.X, ∀ n,
      (P.map (MvPolynomial.eval (s • θ x))).coeff n = s ^ e n * (p.map (ev x)).coeff n := by
  simp only [coeff_map, ← pow_mul] at h ⊢
  choose P p1 p2 using fun n => b.2.2.2.2 (e n) (p.coeff n).1 ⟨(p.coeff n).2, h n⟩
  refine ⟨∑ n ∈ p.support, monomial n (P n), fun s x hx n => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with a
  · exact (w615984 (p1 n) s _).trans (congrArg _ (p2 n x hx).symm)
  · rw [notMem_support_iff.1 a, map_zero, map_zero, mul_zero]

variable (D) in
def v163401 : w902096 D →+* (D.X → ℂ) := (RingHom.pi fun y => Pi.evalRingHom _ y.1).comp (w902096 D).val.toRingHom

theorem v202846 (w924829 : F.w311857) : IsDomain (v163401 D).range := by
  have : Nonempty D.X := ⟨⟨_, w964983.P.w350410⟩⟩
  have : NoZeroDivisors (v163401 D).range := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ z
    exact ((w924829 D _ _ w964983.v715206.w831843).2.2.2.2.2.2.2.1 u.1 v.1 u.2.1 v.2.1 fun y m => congrFun (Subtype.ext_iff.1 z) ⟨y, m.1⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 ⟨x.2, L.w889875⟩)) fun z =>
        Subtype.ext (funext fun x => z x.1 ⟨x.2, L.w889875⟩)⟩
  exact NoZeroDivisors.to_isDomain _

variable (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (c : w122178 D)
include hc ce cn c
theorem w194604 (lv : F.w249175) (w899098 : v568754.w950072) (h : w879198 D k f) {g} (a : D.v463352 D g) : w879198 D k (v276258 D (w343542 g) k f) := by
  obtain ⟨d, d0, H⟩ := conj cn lv a
  obtain ⟨Δ, a1, a2, a3⟩ := v302180 (Γ := D.w499190 (3 * d)) (Λ := D.w499190 3) fun z => ((w899098 D).1 _ (mul_pos three_pos d0)
    ).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right ((w899098 D).1 3 three_pos).1 z)
  refine ⟨w719392 cn hc ce c (w011259 a) h.1, (h.2.image2 (fun φ δ (y : D.X) =>
    v276258 D (w343542 g * w656176 ℝ δ) k (Function.extend Subtype.val φ 0) y) a1).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, w747348, w583709⟩ := a3 γ b
  obtain ⟨β, w462446, e⟩ := H 3 _ w583709
  have q := w964983.G.w379299.mul (w011259 a) (w818455 cn (a2 w747348))
  refine ⟨_, ⟨β, w462446, rfl⟩, δ, w747348, funext fun y => ?_⟩
  beta_reduce
  rw [w081364 γ, w736954 cn _ (w818455 cn b) y.2, ← inv_mul_cancel_right γ δ, w283727, ← mul_assoc, ← e, mul_assoc,
    ← w736954 cn _ q y.2, ← w081364]
  exact congrArg (· / _) (Subtype.val_injective.extend_apply _ _ ⟨_, q.2 _ y.2⟩)

theorem w797422 (a : γ ∈ D.w499190 M) (m : f ∈ D.w414667) : w964983.v276258 D γ k f ∈ D.w414667 :=
  w081364 γ ▸ w719392 cn hc ce c (w818455 cn a) m

theorem w909037 (h : w879198 D k f) : ∃ (d : ℕ) (a : Fin d → w585939 D), (∀ i : Fin d, D.w387038 3 (k * (d - i)) (a i)) ∧
    ∀ y ∈ D.X, f y ^ d + ∑ i, a i y * f y ^ (i : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := h.2.exists_finset_coe
  choose a ha using (lifts_iff_coeff_lifts (f := v163401 D) (∏ φ ∈ s, (X - C φ))).1 (prod_mem fun φ a => by
    obtain ⟨β, b, rfl⟩ := hs.le a
    exact (mem_lifts _).2 ⟨X - C ⟨_, w797422 hc ce cn c b h.1⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩)
  have ev : ∀ n y (hy : y ∈ D.X), (a n).1 y = (∏ φ ∈ s, (X - C (φ ⟨y, hy⟩))).coeff n := fun n y hy =>
    (congrFun (ha n) ⟨y, hy⟩).trans ((coeff_map (Pi.evalRingHom (fun _ : D.X => ℂ) ⟨y, hy⟩) n).symm.trans
      (by simp [Polynomial.map_prod]))
  refine ⟨s.card, fun i => (a i).1, fun i => ⟨(a i).2, fun γ b y hy => ?_⟩, fun y hy => ?_⟩
  · let u := fun (φ : D.X → ℂ) (x : D.X) => φ ⟨_, w893910 (w206181 b) x.2⟩ / D.w825404 (v930430 D γ) x ^ k
    have e : ∀ β, u (fun x => w964983.v276258 D β k f x) = fun x => w964983.v276258 D (β * γ) k f x.1 := fun β =>
      funext fun x => w056069 cn β b x.2
    have bi := (h.2.surjOn_iff_bijOn_of_mapsTo (f := u) fun _ ⟨β, a, p⟩ => p ▸ ⟨_, mul_mem a b, (e β).symm⟩).1
      fun _ ⟨β, a, p⟩ => ⟨_, ⟨_, mul_mem a (inv_mem b), rfl⟩, (e _).trans (by rw [inv_mul_cancel_right]; exact p)⟩
    rw [← hs] at bi
    beta_reduce
    rw [ev _ _ hy, ev _ _ (w893910 (w206181 b) hy), pow_mul, ← v081207 _ _ _ i.2.le]
    exact congrArg (coeff · _) (Finset.prod_nbij u bi.1 bi.2.1 bi.2.2 fun φ _ => congrArg (X - C ·)
      (mul_div_cancel₀ _ (pow_ne_zero k (w733844 cn (w206181 b) hy).1)).symm)
  · have := congrArg (eval (f y)) (monic_prod_X_sub_C (fun φ => φ ⟨y, hy⟩) s).as_sum
    rw [eval_prod, Finset.prod_eq_zero (hs.ge ⟨1, one_mem _, rfl⟩) (by
      beta_reduce
      rw [eval_sub, eval_X, eval_C, w081364, L.w533388, w944984 cn hy, sub_self]), natDegree_finsetProd_X_sub_C_eq_card,
      Finset.sum_range] at this
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← ev] using this.symm

theorem w389093 (w924829 : F.w311857) (h : D.w750543 f) {p : (w902096 D)[X]} (w097175 : p.Monic)
    (e : ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, (p.map (ev y)).eval (w964983.v276258 D γ k f y) = 0) : w879198 D k f := by
  choose B n b using fun i : Fin p.natDegree => (p.coeff i).2.2
  have m : f ∈ D.w414667 := ⟨h, 1 + ∑ i, |B i|, ∑ i, n i, fun y hy => by
    have o := one_le_pow₀ (n := ∑ i, n i) (v207317 y)
    have e := e 1 (one_mem _) y hy
    rw [w081364, L.w533388, w944984 cn hy, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ_comm, w097175.coeff_natDegree,
      map_one, one_mul, Finset.sum_range] at e
    rw [add_mul, one_mul, Finset.sum_mul]
    exact (le_total _ 1).elim (fun l => (l.trans o).trans (le_add_of_nonneg_right (by positivity))) fun l =>
      le_add_of_nonneg_of_le (by positivity) ((w318352 e l).trans (Finset.sum_le_sum fun i _ => (b i y hy).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (v207317 y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _))))⟩
  have := v202846 (D := D) w924829
  refine ⟨m, (((p.map (v163401 D).rangeRestrict).roots.finite_toSet).image Subtype.val).subset ?_⟩
  rintro _ ⟨γ, g, rfl⟩
  refine ⟨(v163401 D).rangeRestrict ⟨_, w797422 hc ce cn c g m⟩, (mem_roots (w097175.map _).ne_zero).2
    ((eval_map_apply _ _).trans (Subtype.ext (funext fun y => ?_))), rfl⟩
  exact (eval_map_apply (ev y.1) _).symm.trans (e γ g y y.2)

omit hc ce c in
theorem w868073 {Γ : Subgroup (w473129 D.n)} (l : ∀ γ ∈ Γ, ∀ x ∈ D.X, w964983.v276258 D γ k f x = f x) {β} (b : β ∈ D.w499190 3)
    (h : γ * β⁻¹ ∈ Γ) (hy : y ∈ D.X) : w964983.v276258 D γ k f y = w964983.v276258 D β k f y := by
  rw [← inv_mul_cancel_right γ β, ← w056069 cn _ b hy]
  exact congrArg (· / _) (l _ h _ (w893910 (w206181 b) hy))

omit hc ce c in
theorem v709014 (lv : F.w249175) (w603763 : v568754.w812411) {r} {θ : w295602 D.n ℝ → Fin r → ℂ} (b : w053045 3 k θ) {Γ} (le : Γ ≤ D.w499190 3)
    {𝒪 : Finset (w473129 D.n)} (o : ∀ β ∈ 𝒪, β ∈ D.w499190 3) (u : ∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) (hy : y ∈ D.X) :
    ∃ j f, f ∈ D.w414667 ∧ (∀ γ ∈ Γ, ∀ x ∈ D.X, w964983.v276258 D γ (k * j) f x = f x) ∧ Set.InjOn (w964983.v276258 D · (k * j) f y) 𝒪 := by
  obtain ⟨⟨_, w925231, -⟩, w450000, w357546, -⟩ := b
  obtain ⟨p1, -, p2⟩ := w603763 D Γ fun γ a => ((lv D 1).1 γ).2 ⟨w206181 (le a), fun _ _ => one_dvd _⟩
  have m := fun β : 𝒪 => w893910 (w206181 (o β β.2)) hy
  choose g g1 g2 w731638 using fun β : 𝒪 => p2 _ (m β) ((fun δ : 𝒪 => v089970 δ.1 y) '' {β}ᶜ) (Set.image_subset_iff.2 fun δ _ => m δ)
    (Set.toFinite _) (by
      rintro ⟨a, b, _, ⟨δ, d, rfl⟩, e⟩
      have := Subtype.ext_iff.1 (w964983.P.v456095 lv dvd_rfl hy ⟨_, mul_mem (inv_mem (o β β.2)) (mul_mem (le b) (o δ δ.2))⟩ (by
        rw [w963817, w963817, ← e, ← w963817, inv_mul_cancel, w964983.P.v834731]))
      exact d (Subtype.ext (u _ β.2 _ δ.2 (by rwa [inv_mul_eq_one.1 this, mul_inv_cancel_right])).symm))
  have w586492 := fun β => p1 (g1 β)
  choose w _ l _ using g1
  choose i hi using fun β => Function.ne_iff.1 (w925231.model.ne _ (m β))
  obtain ⟨n, hn⟩ := exists_injective_nat 𝒪
  obtain ⟨W, hW⟩ := (Set.finite_range w).bddAbove
  choose G a1 a2 a3 w560602 using show ∀ β : 𝒪, ∃ G ∈ w902096 D, v568754.w403676 D Γ (k * W) G ∧ G (v089970 β.1 y) ≠ 0 ∧
      ∀ δ : 𝒪, δ ≠ β → G (v089970 δ.1 y) = 0 from fun β => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hW ⟨β, rfl⟩)
    refine ⟨g β ^ k * (θ · (i β)) ^ d, mul_mem (pow_mem (S := w902096 D) (w586492 β) k) (pow_mem (S := w902096 D) (w357546 _).1 d),
      fun γ a x hx => ?_, mul_ne_zero (pow_ne_zero k (g2 β)) (pow_ne_zero d (hi β)), fun δ e =>
        mul_eq_zero_of_left (pow_eq_zero_iff w450000.ne' |>.2 (w731638 β _ ⟨δ, e, rfl⟩)) _⟩
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [l β γ a x hx, show θ (v089970 γ x) (i β) = D.w825404 (v930430 D γ) x ^ k * θ x (i β) from (w357546 _).2 γ (le a) x hx]
    ring
  have J := fun {γ x} (a : γ ∈ D.w499190 3) (hx : x ∈ D.X) => pow_ne_zero (k * W) (w733844 cn (w206181 a) hx).1
  let f := ∑ β : 𝒪, (n β * D.w825404 (v930430 D β.1) y ^ (k * W) / G β (v089970 β.1 y)) • G β
  have v : ∀ δ : 𝒪, w964983.v276258 D δ (k * W) f y = n δ := fun δ => by
    unfold f
    rw [w964983.v276258, div_eq_iff (J (o δ δ.2) hy), Finset.sum_apply, Finset.sum_eq_single δ (fun β _ d => by
      rw [Pi.smul_apply, w560602 β δ d.symm, smul_zero]) (by simp)]
    exact div_mul_cancel₀ _ (a3 δ)
  refine ⟨W, f, sum_mem (S := w902096 D) fun β _ => (w902096 D).smul_mem (a1 β) _, fun γ a x hx => ?_, fun a p b q e =>
    Subtype.ext_iff.1 (hn (Nat.cast_injective (R := ℂ) ((v ⟨a, p⟩).symm.trans (e.trans (v ⟨b, q⟩)))))⟩
  unfold f
  rw [w964983.v276258, div_eq_iff (J (le a) hx), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, Pi.smul_apply, a2 β γ a x hx, smul_mul_assoc, mul_comm (G β x)]

omit c in
theorem w466517 (lv : F.w249175) (w924829 : F.w311857) (w130284 : v783488.w832119) (w899098 : v568754.w950072) (w603763 : v568754.w812411) : w094337 := by
  classical
  intro D _ k r θ b
  obtain ⟨c, -⟩ := w130284 D
  have w357546 := b.2.2.1
  refine ⟨fun j f => ⟨fun h g a => w194604 hc ce cn c lv w899098 h a.1, fun P w097175 h e => w389093 hc ce cn c w924829 h
    (w097175.map (MvPolynomial.aeval fun i => (⟨_, (w357546 i).1⟩ : w902096 D)).toRingHom) fun γ a y hy => ?_⟩, fun ι _ j f h y hy => ?_⟩
  · have := e (D.w825404 (v930430 D γ) y ^ k)⁻¹ _ (w893910 (w206181 a) hy)
    rw [show _ • θ (v089970 γ y) = θ y from funext fun i => (congrArg _ ((w357546 i).2 γ a y hy)).trans
      (inv_mul_cancel_left₀ (pow_ne_zero k (w733844 cn (w206181 a) hy).1) _), inv_pow, ← pow_mul, ← div_eq_inv_mul] at this
    rw [Polynomial.map_map, ← this]
    exact congrArg (fun φ => eval _ (P.map φ)) (MvPolynomial.ringHom_ext (fun _ => by simp [ev]) fun _ => by simp [ev])
  obtain ⟨Γ, le, 𝒪, w802905, w538570, w179563, w413218, w225275⟩ := v718188 (D.w499190 3) (fun γ i (x : D.X) => w964983.v276258 D γ (k * j i) (f i) x)
    ((Set.Finite.pi' fun i => (h i).2).subset (Set.image_subset_iff.2 fun γ a i => ⟨γ, a, rfl⟩)) fun a b g p e =>
      funext₂ fun i x => (w056069 cn a p x.2).symm.trans ((congrArg (· / _) (congrFun₂ e i ⟨_, w893910 (w206181 p) x.2⟩)).trans
        (w056069 cn b p x.2))
  have s1 : ∀ {w f x}, x ∈ D.X → w964983.v276258 D 1 w f x = f x := fun hx => by rw [w081364, L.w533388, w944984 cn hx]
  replace w225275 := fun i γ a x hx => (congrFun₂ (w225275 γ a) i ⟨x, hx⟩).trans (s1 hx)
  obtain ⟨j₁, f₁, m, l, inj⟩ := v709014 cn lv w603763 b le w538570 w413218 hy
  have mv : ∀ γ ∈ D.w499190 3, ∃ τ : Equiv.Perm 𝒪, ∀ {j f}, (∀ γ ∈ Γ, ∀ x ∈ D.X, w964983.v276258 D γ (k * j) f x = f x) → ∀ y ∈ D.X, ∀ β : 𝒪,
      w964983.v276258 D β (k * j) f (v089970 γ y) = (D.w825404 (v930430 D γ) y ^ k) ^ j * w964983.v276258 D (τ β) (k * j) f y := fun γ a => by
    choose τ t1 t2 using fun β : 𝒪 => w179563 _ (mul_mem (w538570 β β.2) a)
    refine ⟨.ofBijective (fun β => ⟨τ β, t1 β⟩) (Finite.injective_iff_bijective.1 fun β δ e => Subtype.ext (w413218 _ β.2 _ δ.2 (by
      simpa [show τ β = τ δ from Subtype.ext_iff.1 e, mul_assoc] using mul_mem (t2 β) (inv_mem (t2 δ))))),
      fun l y hy β => ?_⟩
    rw [← pow_mul, mul_comm (_ ^ _)]
    exact (div_eq_iff (pow_ne_zero _ (w733844 cn (w206181 a) hy).1)).1 ((w056069 cn _ a hy).trans (w868073 cn l (w538570 _ (t1 β)) (t2 β) hy))
  let F := fun β : 𝒪 => (⟨_, w797422 (k := k * j₁) hc ce cn c (w538570 β β.2) m⟩ : w902096 D)
  have mp : ∀ s x, (nodal s F).map (ev x) = nodal s fun β : 𝒪 => w964983.v276258 D β (k * j₁) f₁ x := fun s x => by
    simp only [nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]; rfl
  obtain ⟨P, hP⟩ := lift b (nodal Finset.univ F) (fun n => j₁ * ((Finset.univ : Finset 𝒪).card - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    rw [mp, mp, funext (t l y hy), sc', ← pow_mul _ j₁]
    exact congrArg (_ * coeff · n) (Equiv.prod_comp τ fun β : 𝒪 => X - C (w964983.v276258 D β (k * j₁) f₁ y))
  choose Q hQ using fun i => lift b (∑ β : 𝒪, C ⟨_, w797422 (k := k * j i) hc ce cn c (w538570 β β.2) (h i).1⟩ *
    nodal (Finset.univ.erase β) F) (fun n => j i + j₁ * ((Finset.univ : Finset 𝒪).card - 1 - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ fun β => ?_
    rw [funext (t l y hy), sc', show ev (v089970 γ y) _ = _ from t (w225275 i) y hy β, Finset.card_erase_of_mem (Finset.mem_univ β),
      pow_add, pow_mul _ j₁, mul_mul_mul_comm]
    exact congrArg (fun p => _ * (_ * coeff p n)) (Finset.prod_equiv τ (by simp) fun _ _ => rfl)
  choose d a a1 a2 using fun i => w909037 hc ce cn c (h i)
  choose R r1 r2 using fun i n => b.2.2.2.2 _ _ (mul_assoc k (j i) _ ▸ a1 i n)
  refine ⟨j₁, f₁, 𝒪, P, Q, fun i => X ^ d i + ∑ n, C (R i n) * X ^ (n : ℕ), ⟨m, (𝒪.finite_toSet.image _).subset
    (Set.image_subset_iff.2 fun γ a => (w179563 γ a).imp fun β p => ⟨p.1, funext fun x => (w868073 cn l (w538570 β p.1) p.2 x.2).symm⟩)⟩,
    w802905, w538570, inj, fun γ a => (w179563 γ a).imp fun β p => ⟨p.1, fun x hx => ⟨w868073 cn l (w538570 β p.1) p.2 hx, fun i =>
      w868073 cn (w225275 i) (w538570 β p.1) p.2 hx⟩⟩, fun i => monic_X_pow_add (degree_sum_fin_lt _), fun s x hx => ?_⟩
  have e : P.map (MvPolynomial.eval (s • θ x)) = nodal Finset.univ fun β : 𝒪 => s ^ j₁ * w964983.v276258 D β (k * j₁) f₁ x :=
    Polynomial.ext fun n => by rw [hP s x hx, mp, sc', pow_mul]
  refine ⟨e.trans (Finset.prod_coe_sort 𝒪 fun β => X - C (s ^ j₁ * w964983.v276258 D β (k * j₁) f₁ x)), fun i => ⟨?_, ?_⟩⟩
  · simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, w615984 (r1 i _), ← r2 i _ x hx]
    refine .trans ?_ (mul_eq_zero_of_right ((s ^ j i) ^ d i) (a2 i x hx))
    rw [mul_add, Finset.mul_sum, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_pow, mul_mul_mul_comm, pow_mul, pow_sub_mul_pow _ n.2.le]
  · rw [← derivative_map, e, show (Q i).map _ = ∑ β : 𝒪, C (s ^ j i * w964983.v276258 D β (k * j i) (f i) x) * nodal
      (Finset.univ.erase β) fun β : 𝒪 => s ^ j₁ * w964983.v276258 D β (k * j₁) f₁ x from Polynomial.ext fun n => by
        simp only [hQ i s x hx, Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul,
          Finset.mul_sum, sc', Finset.card_erase_of_mem (Finset.mem_univ _), pow_add, pow_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _]
    exact w891608 (fun β : 𝒪 => s ^ j i * w964983.v276258 D β (k * j i) (f i) x) _ ⟨1, w802905⟩ (congrArg _ (s1 hx)) (congrArg _ (s1 hx))

end w581521.w240050.K
