import P.M47094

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
