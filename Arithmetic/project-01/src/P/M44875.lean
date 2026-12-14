import P.M41489
import P.M61552
import P.M15703
set_option autoImplicit false

namespace w858682.M.w944558
end w858682.M.w944558
namespace w438756.M.w944558
open w858682 w858682.M.w944558
variable [v139598]
attribute [local irreducible] w456828.w731930
open MvPolynomial w955610 E291425 w740347 w456828 w439130.V.w618655 w456828.C.w193593
open w456828.C (w676138)
open Fintype (card)
noncomputable section
def w943200 (k j : ℕ) (U : ℝ) (a : v641076) : Prop := w901613.w168457 ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def v687841 (N d : ℕ) : (w213904 N d → w687479) →ₗ[w687479] w387038 N w687479 :=
  ⟨⟨w676138, fun a b => by simp [w676138, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [w676138, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : v641076} {ι : Type} [Fintype ι]
theorem w942729 {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (w896229 i k)
theorem v575289 : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (w942729 (by norm_num))
theorem v115716 (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (w213904 N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (w560616 3 20 (Le.pow (Le.add (.v570375 h') .v952775) (Le.add (.v570375 h) .v952775)))
theorem v657442 (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (w560616 1 (i + 1) (Le.mul (.v570375 (w560616 1 0 (Le.add (.v570375 (w718892 0)) .v952775))) (.v570375 h')))
theorem w376445 (fr : w846000) (w : Fin (N + 1) → v641076) (u : w213904 N d → v641076) :
    eval (fun i => (w i : w687479)) (w676138 fun μ => (u μ : w687479)) = (eval w (w676138 u) : v641076) :=
  (congrArg (eval _) (((fr v641076 N d).1 u).2 w687479 (algebraMap v641076 w687479)).symm).trans (map_eval (algebraMap v641076 w687479) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem v122109 : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ v575289) u1
theorem up {j' : ℕ} (h : w943200 k j U a) (l : j ≤ j') : w943200 k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v575289 l) (zero_le_one.trans u1))
theorem v512875 {c : ℕ} (l : c ≤ T 37 k) (h : w901613.w168457 ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : w943200 k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (v122109 u1)))
theorem lo (h : w901613.w168457 ![1, a] ≤ U) : w943200 k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ v575289))
variable (ev : w537404)
include ev
theorem w272534 (p : Prop) [Decidable p] : w943200 k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem w501216 {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → v641076} (l : card ι ≤ T 26 k) (b : v992012 g R) (l' : g ≤ T 26 k)
    (h : ∀ i, w943200 k j U (c i)) : w943200 k (j + 1) U (aeval c R) := v512875 u1 (w161764 (w938509 le_rfl)) (ev.1 ι _ R c _ l (w180293 l' b) (v122109 u1) h)
theorem w065942 {c d : v641076} (p : w943200 k j U a) (q : w943200 k j U b) (r : w943200 k j U c) (s : w943200 k j U d) : w943200 k (j + 1) U (a * b - c * d) := by
  simpa using w501216 u1 ev (c := ![a, b, c, d]) (w942729 (by simp)) (w670820 (w528888 (w727740 0) (w727740 1)) (w528888 (w727740 2) (w727740 3))) (w942729 (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem v580090 {a b : ι → v641076} (l : card ι ≤ T 24 k) (p : ∀ i, w943200 k j U (a i)) (q : ∀ i, w943200 k j U (b i)) : w943200 k (j + 1) U (∑ i, a i * b i) := by
  simpa using w501216 u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (w560616 1 24 (Le.add (.v570375 l) (.v570375 l))))
    (w863732 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => w528888 (w727740 _) (w727740 _)).1
    (w560616 1 24 (Le.add .v952775 (.v570375 l))) (Sum.rec p q)
theorem v454453 {w : ι → v641076} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, w943200 k j U (w i)) :
    w943200 k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using w501216 u1 ev (w161764 l) (w863732 fun i => w180293 ((mul_one _).trans_le (m i)) (w590029 (w727740 i) (μ i))).2
    (w560616 1 24 (Le.mul (.v570375 l) (.v570375 l'))) p
theorem w422513 {w : Fin (N + 1) → v641076} {u : w213904 N d → v641076} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, w943200 k j U (u i)) (q : ∀ i, w943200 k j U (w i)) :
    w943200 k (j + 2) U (eval w (w676138 u)) := by
  simp only [w676138, map_sum, smul_eval]
  refine v580090 u1 ev (w161764 (v115716 h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold w901613.w544947
  split_ifs
  · simpa using v454453 u1 ev ((Fintype.card_fin _).trans_le (w560616 1 20 (Le.add (.v570375 h) .v952775))) (w161764 h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using w272534 u1 ev False
variable (li : w013658) {D : w886607 M κ δ} {Y : Set (w480226 M)} (w807418 : D.w962158 G Y) (w214311 : ∀ x ∈ Y, D.I ≤ w001567 w687479 x)
include li w807418 w214311
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → w687479) →ₗ[w687479] w387038 M w687479) (w659517 : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (w573381 : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → v641076), (∀ i, w943200 k 0 U (u i)) → ∃ v : v641076, w943200 k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → w687479} (h : ∀ r, Φ r u ∈ D.I)
include l w659517 hh w573381 h
theorem v956908 {V : Type} [AddCommGroup V] [Module w687479 V] (φ : (ι → w687479) →ₗ[w687479] V) (z : φ u ≠ 0) : ∃ u' : ι → v641076,
    (∀ i, w943200 k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 w573381 using w573381
  choose v v1 v2 using fun (a : Y × γ) i => w573381 a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => w272534 u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : v641076 → w687479), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, w042049, w182631⟩ := li _ ι V v φ u _ (v122109 u1) v1 (fun a => by rw [← e, v879065.w662836.ev (w214311 _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => v512875 u1 (w938509 l) (p1 i), fun r => by_contra fun n => ?_, w042049, w182631⟩
  obtain ⟨x, m, q⟩ := w807418 _ ⟨n, _, w659517, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap v641076 w687479) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap v641076 w687479) (p2 (⟨x, m⟩, r)))))
theorem w575641 {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → v641076,
    (∀ i, w943200 k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, w042049, w182631⟩ := v956908 u1 ev li w807418 w214311 l Φ w659517 hh w573381 h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => v512875 u1 (c := 2) (w942729 (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => w042049 (congrArg Subtype.val z), fun i o => by simp [w182631 i o]⟩
  rw [show (fun i => ((u' i / u' μ : v641076) : w687479)) = (u' μ : w687479)⁻¹ • fun i => (u' i : w687479) from _root_.funext fun i =>
    (map_div₀ (algebraMap v641076 w687479) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem w749805 (fr : w846000) (l : M ≤ k) (l1 : N ≤ T 20 k) (w079641 : d ≤ T 20 k) (π : w387038 N w687479 →ₐ[w687479] w387038 M w687479)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → w387038 M w687479} {z : ℕ} (w512847 : ∀ i, (Z i).IsHomogeneous z)
    (w659517 : d + z ≤ G) (w573381 : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → v641076) (q : Fin (M + 1) → v641076) (c : w687479), c ≠ 0 ∧ (∀ i, w943200 k 2 U (w i)) ∧
      w856118 U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : w687479)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → w213904 N d → w687479} (h : ∀ g, π (w676138 (a (r g))) * Z (s g) - π (w676138 (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (w676138 (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × w213904 N d → v641076, (∀ i, w943200 k 6 U (a' i)) ∧ (∀ g, π (w676138 fun μ => a' (r g, μ)) * Z (s g) -
      π (w676138 fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (w676138 fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × w213904 N d → w687479) →ₗ[w687479] w387038 M w687479 := π.toLinearMap ∘ₗ v687841 N d ∘ₗ LinearMap.funLeft w687479 w687479 (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr w687479 N d).1 _).1
  refine (v956908 u1 ev li w807418 w214311 (j := 5) (w161764 (v657442 l (v115716 l1 w079641))) (fun g => LinearMap.mulRight w687479 (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight w687479 (Z (r g)) ∘ₗ L (s g)) w659517 (fun g u => ((hL _ u).mul (w512847 _)).sub ((hL _ u).mul (w512847 _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ w687479 D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := w573381 x m
  have t := fun (u : Fin (M + 1) × w213904 N d → v641076) (p : ∀ i, w943200 k 0 U (u i)) i => w422513 u1 ev l1 w079641 (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, w065942 u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (w676138 fun μ => (u (r g, μ) : w687479)) * _ - π (w676138 fun μ => (u (s g, μ) : w687479)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, w376445 fr, w376445 fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem w677744 (fr : w846000) (l : M ≤ k) (l1 : δ ≤ T 20 k) (w079641 : d ≤ T 20 k) (w659517 : d + δ ≤ G)
    (w573381 : ∀ x ∈ Y, ∃ p : Fin (M + 1) → v641076, w856118 U p ∧ x = fun i => (p i : w687479)) {f : Fin (M + 1) × w213904 M δ → v641076} (c1 : ∀ i, w943200 k 6 U (f i))
    {c : w687479} (c0 : c ≠ 0) (hc : ∀ i, (w676138 fun μ => (f (i, μ) : w687479)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → w387038 M w687479}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × w213904 M d → v641076, (∀ q, w943200 k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (w676138 fun μ => (g' (l, μ) : w687479)) * w676138 (fun μ => (f (l, μ) : w687479)) ∈ D.I := by
  have hf := fun N d u => ((fr w687479 N d).1 u).1
  choose γ hγ using fun l => (fr w687479 M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × w213904 M d) → w687479) →ₗ[w687479] w387038 M w687479, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (w676138 fun μ => u (some (l, μ))) * w676138 (fun μ => (f (l, μ) : w687479)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight w687479 _ ∘ₗ v687841 M d ∘ₗ LinearMap.funLeft w687479 w687479 fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (w575641 u1 ev li w807418 w214311 (j := 10) (Fintype.card_option.trans_le (w560616 1 24 (Le.add (.v570375 (v657442 l (v115716 (w718892 20) w079641)))
    .v952775))) (fun _ : Unit => Φ) w659517 (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := w573381 x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, w065942 u1 ev (up u1 (q none) (Nat.zero_le _)) (v454453 u1 ev (w := fun _ : Unit => p i) (w942729 (by simp))
      (w560616 1 20 (Le.add (.v570375 w079641) (.v570375 l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (v580090 u1 ev ((Fintype.card_fin _).trans_le
        (w560616 1 0 (Le.add (.v570375 (w718892 0)) .v952775))) (fun l => w422513 u1 ev (w718892 20) w079641 (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => w422513 u1 ev (w718892 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (w272534 u1 ev True), ?_⟩⟩
    simp [e, w376445 fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem w885962 (fr : w846000) {κ d : ℕ} {u u' : w213904 (κ + 1) d → w687479} {μ : w213904 (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : w117276 (w676138 u) ∣ w117276 (w676138 u')) : Associated (w117276 (w676138 u)) (w117276 (w676138 u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr w687479 κ d).2.2.2
  have z : w117276 (w676138 u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (w117276 (w676138 u')).totalDegree ≤ (w117276 (w676138 u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem w996675 (par : w410146) (w234448 : w842685) (pt : v441779) (li : w013658) (ev : w537404) (fr : w846000) : w604155 := fun M κ δ D k G ok w130028 U u1 low => by
  obtain ⟨d, w614456, e, n, u, a, μ, nd, p, μ1, μ2, w552374⟩ := par M κ δ D k G ok
  obtain ⟨t, w420966, C₀, ce⟩ := w234448 M κ δ D k G ok
  have w807418 := pt M κ δ D k G ok ((w433651 40 k).trans w130028) U low
  have le := ok.le
  have w704268 : M ≤ k := by omega
  have w153041 : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have w702372 : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (w560616 1 0 (Le.add (.v570375 (w718892 0)) .v952775))
  have l1 : κ + 1 ≤ T 20 k := w560616 1 0 (Le.add (.v570375 (w718892 0)) .v952775)
  have w234606 : M ≤ T 20 k := w718892 20
  have w752791 : δ ≤ T 20 k := w718892 20
  have lt : t ≤ T 20 k := w161764 w420966
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (w560616 1 20 (Le.add (.v570375 h) (.v570375 h'))).trans w130028
  have hf := fun N d u => ((fr w687479 N d).1 u).1
  have nn : ∀ i, w943200 k 1 U (n i) := fun i => v512875 u1 (w161764 ((nd i).trans w614456))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (v122109 u1)))
  have hw : ∀ p : Fin (M + 1) → v641076, w856118 U p → ∃ w : Fin (κ + 1 + 1) → v641076, (∀ i, w943200 k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : w687479)) (v424999 e (fun i => (n i : w687479)) P) = eval (fun i => (w i : w687479)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), v580090 u1 ev (w161764 w702372) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (w092896 _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, w560602⟩ := w575641 u1 ev li w807418 (fun _ => And.left) (j := 4) (w161764 (v115716 l1 w614456))
    (fun _ : Unit => (v424999 e fun i => (n i : w687479)).toLinearMap ∘ₗ v687841 _ d) (d := d) (g w614456 (Nat.zero_le _)) (fun _ u => w397236 _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, w247127, w187560⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, w422513 u1 ev l1 w614456
      (fun i => up u1 (q i) zero_le_two) w247127, by rw [one_mul, r]; exact (w187560 _).trans (w376445 fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) w552374
  have as := w885962 fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [w560602 i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', w747348, w583709, w462446⟩ := w749805 u1 ev li w807418 (fun _ => And.left) fr w704268 l1 w614456 _ (fun _ => w397236 _ _) (isHomogeneous_X w687479)
    (g w614456 (w942729 (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, w247127, w187560⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, w247127, h, r ▸ w187560, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr w687479 M δ).2.1 _ (D.w169362 i)
  have w042989 : D.F (e 0) ∉ D.I := fun m => v859285 e p.ind (v879065.v202846 D.prime D.hom D.w169362 (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, w915672⟩ := w749805 u1 ev li w807418 (fun _ => And.left) fr w704268 w234606 w752791 (AlgHom.id _ _) (fun _ => id) D.w169362 (g w752791 w752791)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := v879065.v532100 D.prime D.hom D.w169362 (F' := fun i => w676138 fun μ => (f' (i, μ) : w687479)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) w042989
  have c0 : c ≠ 0 := fun z => w915672 (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => w677744 u1 ev li w807418 (fun _ => And.left) fr w704268 w752791 lt (g lt w752791)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : v641076)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, w943200 k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (w747348 i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ w213904 (κ + 1) d ⊕ Fin (M + 1) × w213904 (κ + 1) d ⊕ Fin (M + 1) × w213904 M δ ⊕
      Fin (M + 1) × Fin (M + 1) × w213904 M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := w161764 (v115716 l1 w614456)
    have : _ ≤ T 25 k := w161764 (v657442 w704268 (v115716 l1 w614456))
    have : _ ≤ T 25 k := w161764 (v657442 w704268 (v115716 w234606 w752791))
    have : _ ≤ T 25 k := v657442 w704268 (v657442 w704268 (v115716 w234606 lt))
    have : T 20 k ≤ T 25 k := w161764 le_rfl
    have : 9 * T 25 k ≤ T 30 k := w560616 1 25 (Le.mul .v952775 (.v570375 le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (w560616 2 37 (Le.pow (.v570375 le_rfl) .v952775) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold w681938.A
    simp only [w681938.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.w403806, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, w583709, w462446⟩
  · simp only [w681938.F, w681938.w823596, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end w438756.M.w944558
