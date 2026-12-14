module
public import P.M97251
public import P.M84034

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure w979426 where
  frame : Φ → Frame F K
  w931462 : HeightOneSpectrum (𝓞 F) → Set Φ
  w404215 : InfinitePlace F → Set Φ
  w749894 : ∀ l, (w931462 l).Nonempty
  w838483 : ∀ v, (w404215 v).Nonempty

def Frame.w475886 (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.w021049 (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace w979426

variable (S : w979426 F K Φ)

def v142819 (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.w931462 l, (S.frame c).triv k s ∈ (S.frame c).v942309 l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.w613927 (l.valuation_le_one a) (h.2 c hc)⟩

def v922057 (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.v142819 E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.w404215 v, (S.frame c).v232916 v B ((S.frame c).triv k s)

structure w026892 (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).v838020 ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).v702672 D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem v903242 : s ∈ S.v142819 E k l ↔
    s ∈ E ∧ ∀ c ∈ S.w931462 l, (S.frame c).triv k s ∈ (S.frame c).v942309 l := Iff.rfl

theorem v888220 : s ∈ S.v922057 E k ↔ ∀ l, s ∈ S.v142819 E k l := Submodule.mem_iInf _

private theorem w669563 : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem w501385 (h : s ∈ S.v922057 E k) : s ∈ E := by
  obtain ⟨l⟩ := w669563 (F := F)
  exact (v888220.1 h l).1

theorem w546049 {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.v142819 E k l) : c • s ∈ S.v142819 E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.w613927 hc (h.2 c' hc')⟩

theorem w197672 (h : s ∈ S.v142819 E k l) (h' : t ∈ S.v142819 E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.v142819 E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.w571364]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem w396086 (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem w920969 {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.v922057 E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.v922057 E' (k * m) := by
  refine v888220.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [w396086]
  exact Subring.prod_mem _ fun i _ => (v888220.1 (h i) l).2 c hc

theorem w691877 {c : Φ} (hc : S.w931462 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).w549286 l W y G) {n D : ℕ} (hE : S.w026892 E k n D) :
    s ∈ S.v142819 E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [v903242, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.w855179, hW.w584839 (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem w126231 {c : Φ} (hc : c ∈ S.w404215 v) (s : K) :
    (S.frame c).v232916 v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.w404215 v => (S.frame c).v232916 v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem v782938 (s : K) :
    ∃ c ∈ S.w404215 v, S.norm B k v s = (S.frame c).v232916 v B ((S.frame c).triv k s) := by
  have := (S.w838483 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.w404215 v => (S.frame c).v232916 v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem v466085 (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.v782938 (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.v468008 _

theorem v789241 (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.v782938 (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.w784321 _ _).trans (add_le_add (w126231 hc s) (w126231 hc t))

omit [NumberField F] [Finite Φ] in
theorem v434243 (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.w226007]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem v355452 (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.v782938 (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.w571364]
  exact (Frame.w707135 _ _).trans
    (mul_le_mul (w126231 hc s) (w126231 hc t) (Frame.v468008 _) (v466085 s))

theorem v451351 {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.v782938 (B := B) (k := 0) (v := v) 1
    have h1 := Frame.w459205 (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (v355452 _ _).trans (mul_le_mul_of_nonneg_left (ih _) (v466085 _))

end w979426

end w439130.w250134
