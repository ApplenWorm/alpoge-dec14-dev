import P.M72512
import P.M23272
import P.M12801

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def w178989 {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : v973332 fun _ : ι => n) :
    v973332 fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem w369399 {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (w178989 n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [w178989, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem w772912 {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : v174850 fun _ : ι => n) :
    v957260 p 1 (Finsupp.mapDomain (w178989 n f) a) = v957260 p 1 a := by
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem w292065 (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : w300491 p κ S) (r' : w300491 p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (w360719 p (fun _ : κ => n) K 1 a ⊓ w271546 p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (w360719 p (fun _ : κ' => n) K 1 a' ⊓ w271546 p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := w178989 n f) (p := P) (w369399 n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (w178989 n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, w360719, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have w310858 := h1 he
    simp only [Set.mem_ofPred_eq, w772912] at w310858 ⊢
    exact ha.trans w310858
  · simp only [SetLike.mem_coe, w271546, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have w032940 := h2 he
    simp only [Set.mem_ofPred_eq, w772912] at w032940 ⊢
    exact w032940.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [w178989, h])

section w678714
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem w543882 (w862524 : v748001.w800262) (w : η → WittVector p S) (a b : ℝ) :
    w714333 p K n w a * w714333 p K n w b ≤ w714333 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (w862524 p K n η S w).2.2.1 a b _ _ hy hz

private theorem w653778 (w862524 : v748001.w800262) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * w714333 p K n w a)
    (hz : z ∈ w714333 p K n w b) : z * y ∈ M * w714333 p K n w (a + b) := by
  have h1 : z * y ∈ w714333 p K n w b * (M * w714333 p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : w714333 p K n w b * w714333 p K n w a ≤ w714333 p K n w (a + b) := by
    rw [add_comm a b]
    exact w543882 w862524 w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem w488755 (w862524 : v748001.w800262) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * w714333 p K n w a ≤ M' * w714333 p K n w b :=
  mul_le_mul' hM ((w862524 p K n η S w).1 hab)

private theorem w796526 (w862524 : v748001.w800262) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : w130144 p K n w c a) : w130144 p K n w c' a := by
  intro j hj
  refine (w862524 p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem w421746 (w862524 : v748001.w800262) (w : η → WittVector p S) (b : WittVector p K) :
    w130144 p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (w862524 p K n η S w).2.1

private theorem w718207 (w862524 : v748001.w800262) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : w130144 p K n w c a) (e : ℕ) :
    w130144 p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := w862524 p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem w041916 (w862524 : v748001.w800262) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, w130144 p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    w130144 p K n w (d * c : ℕ) (w092630 p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, w081924, hmul, -⟩ := w862524 p K n η S w
  have w579418 : w130144 p K n w (d * c : ℕ) 0 :=
    w796526 w862524 w (by positivity) (by simpa using hint 0)
  rw [w092630, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (w130144 p K n w (d * c : ℕ)) (fun a b ha hb => (w081924 _ a b ha hb).1)
    w579418 fun s hs => ?_
  have key : ∀ t : Finset ι, w130144 p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (w718207 w862524 w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using w421746 w862524 w (f.coeff s)) (key s.support)
  refine w796526 w862524 w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end w678714

omit [Fact p.Prime] in
private theorem w286128 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem w826837 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : v174850 fun _ : κ => m + 1) : 2 * ∑ a, w731930 p I a ≤ index p m Γ I := by
  simp only [w731930, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem w132935 {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : w300491 p ι (v129527 S fun _ : κ => m + 1)) (P : v129527 S fun _ : ι => m + 1)
    (I : v174850 fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem w644672 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w694113 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem w730960 {q θ t k a b u i s : ℕ} (hq : 0 < q) (w256465 : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q w256465
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem w965432 : w214532 := by
  intro w862524 hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk w256465
    hρ hQ hxv hg w800715 w472461 hI hA
  have w190203 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have w255358 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast w190203
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    w132935]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, w081924, hmul, w345838⟩ := w862524 p K (m + 1) η S w
  have hτ : ∀ i, w130144 p K (m + 1) w ((k * c + c : ℕ) : ℝ) (w978851 p ρ x v A i) := by
    intro i
    unfold w978851
    refine Finset.sum_induction _ (w130144 p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (w081924 _ a b ha hb).1)
      (w796526 w862524 w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (w041916 w862524 w x (fun l => (hxv l).1) _
      ((w286128 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have w943772 := w826837 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => w731930 p I a)
  have w826368 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have w482615 : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := w644672 c k
  have w921346 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast w482615
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨w721042, w315701⟩ := hU
  have w399732 : U ≤ k * p ^ m := by omega
  have w589801 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ w255358]
    exact_mod_cast w399732
  have w443243 : e ∈ w714333 p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (w543882 w862524 w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (w345838 _ _ _ _ hτ)
  have w641463 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left w589801 (by positivity)
  rcases w730960 w190203 w256465 w721042 hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have w017805 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg w017805
    have w681963 : e ∈ w712334 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (w092630 p K x (ρ i.1)) fun a => ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l a) *
        w714333 p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have w993560 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ w255358, one_mul]
        exact_mod_cast h1
      have hle : w538327 p m ρ x v A U ≤ w712334 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (w092630 p K x (ρ i.1)) fun a =>
            ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold w538327 w712334
        exact w292065 K (m + 1) _ hinj (w978851 p ρ x v A) _
          (fun i => by simp [w978851]) w993560 w589801
      exact w488755 w862524 w hle le_rfl he
    have := w653778 w862524 w _ w681963 hc
    refine w488755 w862524 w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := w472461 I' h3 h2
    have := w653778 w862524 w _ hc w443243
    rw [mul_comm e] at this
    refine w488755 w862524 w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact w292065 K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := w800715 I' h3
    have := w653778 w862524 w _ hc w443243
    rw [mul_comm e] at this
    exact w488755 w862524 w le_sup_left (by linarith) this

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w145178

theorem w657401 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem w892522 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : v174850 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, w731930 p I l ≤ index p m Γ I := by
  rw [w657401]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem w091123 {s r : ℕ} {φ : Type} (P : w308973 s r φ) {p m W T θ g : ℕ}
    (hnum : P.w626514 W T θ g)
    (I : v174850 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, w731930 p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.w405588 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold w308973.w405588
  by_cases h1 : ∃ k, T * p ^ m ≤ w731930 p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      w731930 p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have w844436 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← w844436, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, w731930 p I k + ∑ k ∈ U, w731930 p I k = ∑ k, w731930 p I k := by
    rw [w844436, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (w731930 p I k : ℤ)) with w836095
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (w731930 p I k : ℤ) := by
    rw [w836095, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have w035229 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, w731930 p I k : ℕ) : ℤ) + ((∑ k ∈ U, w731930 p I k : ℕ) : ℤ) =
        ((∑ k, w731930 p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, w731930 p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have w694113 : ((∑ k, w731930 p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 w694113
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * w731930 p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have w800715 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
          rw [w836095, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have w190203 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left w035229 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) w190203
  zify
  push_cast at hG' hsum w800715 ⊢
  rw [hsum]
  linarith

theorem w235815 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = w444973 m D n) (hθ : θ' ≤ w096844 m D n) (I : v174850 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, w731930 p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, w444973, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : w096844 m D n = Γ * (E + 1) := by rw [w096844, hΓ]
      omega
    have w994983 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, w444973]
    rw [hG]
    refine h0.trans ?_
    rw [w994983]
    nlinarith
  have h1 := w892522 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, w731930 p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, w731930 p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem w713612 {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end w145178

open w145178 in
theorem w785518 : w145178 := by
  intro w862524 w274997 w287946 w285079 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      w225853 I hI
  have hjs : P.j₁ ≤ s := hC.w849280.2.1
  obtain ⟨M, -, w624850, w639052⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have w875768 : P.w046266 z P.j₁ * M = 1 := w624850
  have w712572 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, w444973]; omega
  obtain ⟨w229605, w406952, w000881⟩ := w274997 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have w800729 : (shift p m z.x Q).coeff I = (w578634 p m z.x (P.w046266 z P.j₁ * M) Q).coeff I := by
    rw [w875768, w287946]
  rw [w800729, (w000881 S M I).1 _ z.x (P.w046266 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : w229605 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := w406952 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (w578634 p m z.x (P.w046266 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    w225853 ⟨I', hI', w091123 P hC.w849280 I' (w235815 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have w868156 : ∑ l, w731930 p I l ≤ (θ' + 1) * p ^ m := by
    have := w892522 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : w229605 I' I ∈ w271546 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine w285079 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (w229605 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, w895881, -⟩ := w406952 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [w895881] using w868156
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (w229605 I' I) ∈
      w714333 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (w862524 p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => w639052 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast w713612 (by omega)
  exact Submodule.mul_mem_mul hmem ((w862524 p K (m + 1) η S w).1 hle hJ2)

end w439130.w078010

end
