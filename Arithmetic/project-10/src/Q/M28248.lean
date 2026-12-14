module
public import Q.M18194

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w544864
variable {σ k : Type*} [Field k]

def w757011 (u : σ → ℤ) (e : ℤ) : w560912 (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1 : (MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c + e * a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [w204929.w431434 hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G * H).coeff a).support, Finsupp.weight u c + e * a ≤ x + y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : Finsupp.weight u d + e * p.1 ≤ x := hG p.1 d hd
    have h2 : Finsupp.weight u f + e * p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith

theorem w547242 {u : σ → ℤ} {e x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (w757011 u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x := Iff.rfl

theorem w295301 (u : σ → ℤ) (e : ℤ) : Monotone (w757011 (k := k) u e).F := fun x y hxy G hG =>
  w547242.2 fun a c hc => (w547242.1 hG a c hc).trans hxy

theorem w661711 (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (w757011 u e).F 0 := by
  refine w547242.2 fun a d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; rw [algebraMap_eq] at hd; rw [w204929.w431434 hd]; simp
  · simp at hd

theorem w560129 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (w757011 u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (w757011 u e).F x := by
  have h := congrArg (fun φ => φ P) (aeval_unique T)
  rw [h]
  exact w560912.w380315 (w757011 u e) (w295301 u e) (w661711 u e) u _ x P hg hP

theorem w108030 {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem w393267 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (w895881 : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ w821299 u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  have h := w560129 T (fun v => (u v : ℤ)) 0 0 P ?_ ?_
  · refine (w895881 _).2 fun c hc => ?_
    have := w547242.1 h a c hc
    rw [w891024] at this
    simpa using this
  · intro v w573381
    have hvt : v ∈ t := (mem_supported.1 hP) (Finset.mem_coe.2 w573381)
    refine w547242.2 fun b c hc => ?_
    have := (w895881 _).1 (hT v hvt b) c hc
    rw [w891024, hu v hvt]
    simp only [zero_mul, add_zero, Nat.cast_zero]
    exact_mod_cast this
  · intro c hc
    rw [w891024]
    exact_mod_cast (w895881 P).1 hP c hc
end w544864

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem w633124.w858843 (hT : w633124 w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : w821299 w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  have H := w544864.w560129 (T i) (fun v => (w v : ℤ)) 1 N P ?_ ?_
  · intro c hc
    have := w544864.w547242.1 H a c hc
    rw [w891024] at this
    omega
  · intro v _
    refine w544864.w547242.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [w891024]
    omega
  · intro c hc
    rw [w891024]
    exact_mod_cast h c hc

theorem w633124.w735425 (hT : w633124 w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : w423888 w s P) (i : α)
    (a : ℕ) : w423888 w (s - a) ((T i P).coeff a) := by
  have H := w544864.w560129 (T i) (fun v => -(w v : ℤ)) (-1) (-(s : ℤ)) P ?_ ?_
  · intro c hc
    have := w544864.w547242.1 H a c hc
    rw [w544864.w108030] at this
    omega
  · intro v _
    refine w544864.w547242.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [w544864.w108030]
    omega
  · intro c hc
    rw [w544864.w108030]
    have := h c hc
    omega

theorem w633124.v605429 (hT : w633124 w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} :=
  w544864.w393267 (T i) _ _ (fun v w573381 => if_pos w573381) (w204929.w889348 _)
    (fun v w573381 b => supported_mono (fun u (hu : rk u ≤ rk v) => lt_of_le_of_lt hu w573381) (hT.supp i v b))
    h a

namespace w544864
theorem w162647 (hT : w633124 w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (w190408 : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨a, G, hG, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  have hat : a ≤ t := ht F a hF (dvd_mul_right _ _)
  obtain ⟨i, hD⟩ := hT.ker F hF
  set D := (T i F).coeff 1 with w134855
  have w787003 : Prime F := hF.prime
  have w184031 : ¬ F ∣ D := by
    intro hdvd
    have hF0 : F ≠ 0 := hF.ne_zero
    have hW : w821299 w (weightedTotalDegree w F) F := (w738450 _ _).2 le_rfl
    have h1 := hT.w858843 hW i 1
    obtain ⟨c, hc⟩ := (ne_zero_iff).1 hD
    have hc' : c ∈ D.support := mem_support_iff.2 hc
    have hpos := h1 c hc'
    have w348618 : w821299 w (weightedTotalDegree w F - 1) D := fun d hd => by
      have := h1 d hd; omega
    have h2 := w348618.v873494 hD hdvd
    rw [w738450] at h2
    omega
  obtain ⟨U, hU⟩ : Polynomial.X ∣ T i F - Polynomial.C F := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hT.zero, sub_self]
  have w416294 : U.coeff 0 = D := by
    have := congrArg (fun q => q.coeff 1) hU
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, one_ne_zero, if_false, sub_zero] at this
    rw [w134855, this, mul_comm, Polynomial.coeff_mul_X]
  have w736504 : T i F = Polynomial.X * U + Polynomial.C F := by rw [← hU]; ring
  obtain ⟨E, hE⟩ : Polynomial.X * U + Polynomial.C F - Polynomial.X * U ∣
      (Polynomial.X * U + Polynomial.C F) ^ a - (Polynomial.X * U) ^ a := sub_dvd_pow_sub_pow _ _ _
  rw [add_sub_cancel_left] at hE
  have w246785 : T i (F ^ a * G) = Polynomial.X ^ a * (U ^ a * T i G) + Polynomial.C F * (E * T i G) := by
    rw [map_mul, map_pow, w736504, ← sub_add_cancel ((Polynomial.X * U + Polynomial.C F) ^ a)
      ((Polynomial.X * U) ^ a), hE]
    ring
  have w639332 : (T i (F ^ a * G)).coeff a = D ^ a * G + F * (E * T i G).coeff a := by
    rw [w246785, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have := Polynomial.coeff_X_pow_mul (U ^ a * T i G) a 0
    rw [zero_add] at this
    rw [this, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, w416294, hT.zero]
  refine ⟨i, a, hat, fun hdvd => ?_⟩
  rw [w639332] at hdvd
  have h3 : F ∣ D ^ a * G := (dvd_add_left (dvd_mul_right F _)).1 hdvd
  rcases w787003.dvd_or_dvd h3 with h4 | h4
  · exact w184031 (w787003.dvd_of_dvd_pow h4)
  · exact hG h4
end w544864

theorem w613539 [Infinite k] (hT : w633124 w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : w821299 w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ w821299 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, w469112 T τ → ∀ s, w423888 w s (τ P) → w423888 w (s - t) (τ Q) := by
  classical
  set S : Set (MvPolynomial σ k) := {Q | ∃ i, ∃ a ≤ t, Q = (T i P).coeff a} with hS
  set W : Submodule k (MvPolynomial σ k) := Submodule.span k S with hW
  have good : ∀ Q ∈ W, w821299 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, w469112 T τ → ∀ s, w423888 w s (τ P) → w423888 w (s - t) (τ Q) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, hat, rfl⟩ := hx
      refine ⟨fun c hc => ?_, hT.v605429 hl i a, fun τ hτ s hs => ?_⟩
      · have := hT.w858843 hN i a c hc; omega
      · rw [hτ]
        exact (hT.w735425 hs i a).mono (by omega)
    | zero =>
      exact ⟨w821299.v665726 _, zero_mem _, fun τ _ s _ => by rw [map_zero]; exact w423888.v665726 _⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, add_mem hx.2.1 hy.2.1, fun τ hτ s hs => by
        rw [map_add]; exact (hx.2.2 τ hτ s hs).add (hy.2.2 τ hτ s hs)⟩
    | smul c x _ hx =>
      exact ⟨hx.1.smul c, Subalgebra.smul_mem _ hx.2.1 c, fun τ hτ s hs => by
        rw [map_smul]; exact (hx.2.2 τ hτ s hs).smul c⟩
  let ι := {q // q ∈ (UniqueFactorizationMonoid.factors P).toFinset}
  let p : ι → Submodule k W := fun q =>
    Submodule.comap W.subtype ((Ideal.span {q.1}).restrictScalars k)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q htop
    have hq := Multiset.mem_toFinset.1 q.2
    obtain ⟨i, a, hat, hnd⟩ := w544864.w162647 hT hP
      (UniqueFactorizationMonoid.irreducible_of_factor _ hq)
      (UniqueFactorizationMonoid.dvd_of_mem_factors hq) ht
    have hmem : (T i P).coeff a ∈ W := Submodule.subset_span ⟨i, a, hat, rfl⟩
    have h2 : (⟨_, hmem⟩ : W) ∈ p q := htop ▸ Submodule.mem_top
    simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton] at h2
    exact hnd h2
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨h1, h2, h3⟩ := good x.1 x.2
  refine ⟨x.1, WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1)
    fun z hz w138866 w500641 => ?_, h1, h2, h3⟩
  obtain ⟨q, hq, w904699⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz w138866
  apply hx ⟨q, Multiset.mem_toFinset.2 hq⟩
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  exact w904699.symm.dvd.trans w500641

end w548559
