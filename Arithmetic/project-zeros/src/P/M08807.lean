module
public import P.M51897
public import P.M49518
public import P.M64423
public import P.M64247
public import P.M22454

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466
open w357961.w904492.w042289 w357961.w904492.w151658

section Helpers

variable {K : Type} [Field K]

theorem w616367 {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • v749107 (v455516 x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [v455516, v749107]
  · refine ⟨x, hx, ?_⟩
    simp only [v455516, hx, ite_false, v749107, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem w489814 {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (w781849 (v749107 s) e * w270753 f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, w781849, w270753]
  induction s using OnePoint.rec with
  | infty =>
    simp only [v749107, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [v749107, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem v916809 {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [v747052.Sub.v186788]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
    refine v747052.Sub.v501117.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [w744018, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem w262186 {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : v747052.Sub.v663963 T (⊥ : M.Sub κ) = ⊥ := by
  have w441061 : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) w441061
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply v747052.Sub.ext
  intro x
  simp only [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (v089970 M.W (LinearMap.toMatrix' g)) hx
    rwa [← w963817, hL, v834731, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem w857163 (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * w555703 F G + (n - 1 - i) * w555703 F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem w376508 {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ w555703 F G * (n - 1) := by
  refine (w857163 n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem w091144 (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem w084522 (hδ : 1 ≤ w555703 F G) : (F.coeff (w555703 F G), G.coeff (w555703 F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (w555703 F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (w555703 F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : w555703 F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : w555703 F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem w054601 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (w555703 F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (w555703 F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      w781849 (v749107 s) e * w165934 u (w555703 F G * (n - 1) + 1) e * w244730 F G (w555703 F G) n =
        c • w781849 (v749107 (w689577 F G s)) n := by
  have hS : w244730 F G (w555703 F G) n =
      w270753 (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (w555703 F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, w884667 u (fun i => Nat.lt_succ_of_le (w376508 i.2)) e]
  have w795580 : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := w376508 (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, w167635⟩ := w616367 (w084522 hδ)
    refine ⟨u.coeff (e - (w555703 F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : w689577 F G OnePoint.infty = v455516 (F.coeff (w555703 F G)) (G.coeff (w555703 F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have w908846 := congrArg (fun p => w781849 p n () i) w167635
    simp only [w386714, Matrix.smul_apply, smul_eq_mul] at w908846
    rw [w489814 _ w795580, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * w555703 F G + (n - 1 - i) * w555703 F G = w555703 F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (w555703 F G * (n - 1) + 1)) + ((i : ℕ) * w555703 F G + (n - 1 - i) * w555703 F G) := by
      rw [hsum]
      omega
    have w779249 : G.natDegree ≤ w555703 F G := le_max_right _ _
    have w995398 : F.natDegree ≤ w555703 F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (w857163 n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ w779249) (natDegree_pow_le_of_le _ w995398),
      coeff_pow_of_natDegree_le w779249, coeff_pow_of_natDegree_le w995398]
    have w696653 : G.coeff (w555703 F G) ^ (i : ℕ) * F.coeff (w555703 F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * w781849 (v749107 (v455516 (F.coeff (w555703 F G)) (G.coeff (w555703 F G)))) n () i := w908846
    rw [w696653]
    ring
  | coe a =>
    obtain ⟨w, hw, w167635⟩ := w616367 (w091144 hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : w689577 F G (a : OnePoint K) = v455516 (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have w908846 := congrArg (fun p => w781849 p n () i) w167635
    simp only [w386714, Matrix.smul_apply, smul_eq_mul] at w908846
    rw [w489814 _ w795580, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have w696653 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * w781849 (v749107 (v455516 (F.eval a) (G.eval a))) n () i := w908846
    rw [eval_mul, eval_mul, eval_pow, eval_pow, w696653]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : w322504.{0} K} {F G : K[X]}

theorem w810258 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (𝔟 : w657597 M) (s : OnePoint K)
    (e : ℕ) : (w939071 F G (w555703 F G) 𝔟.b e).map (w781849 (v749107 s) e) ≤ 𝔟.v892529 (v749107 (w689577 F G s)) := by
  unfold w939071
  rw [w322504.v818941]
  refine iSup_le fun n => ?_
  rw [w322504.v818941]
  refine iSup_le fun u => ?_
  rw [w322504.v818941]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := w054601 hFG hδ s hu
  rw [v747052.Sub.v708928, v747052.Sub.v708928, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, v747052.Sub.w679744]
    exact bot_le
  · rw [v916809 hc0]
    exact le_iSup (fun m => (𝔟.b m).map (w781849 (v749107 (w689577 F G s)) m)) n

theorem w329473 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (𝔟 : w657597 M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (w781849 (v749107 (w689577 F G s)) n) ≤
      (w939071 F G (w555703 F G) 𝔟.b (w555703 F G * (n - 1) + 1)).map
        (w781849 (v749107 s) (w555703 F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (w555703 F G * (n - 1) + 1) ≤ w555703 F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := w054601 hFG hδ s hu
  have w697155 : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (w244730 F G (w555703 F G) n)).map (w165934 1 (w555703 F G * (n - 1) + 1)
      (w555703 F G * (n - 1) + 1)) ≤ w939071 F G (w555703 F G) 𝔟.b (w555703 F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (v747052.Sub.v146988 _ hmem)
  rw [v747052.Sub.v708928, v747052.Sub.v708928, hc, v916809 w697155]

theorem w684109 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) {n e : ℕ} (he : w555703 F G * n ≤ e)
    (c : Fin n × Fin (w555703 F G) → K)
    (hc : Matrix.mulVec (w270753 (fun p : Fin n × Fin (w555703 F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have w795580 : ∀ p : Fin n × Fin (w555703 F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := w376508 (F := F) (G := G) p.1.2
    have h2 : w555703 F G * (n - 1) + w555703 F G = w555703 F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have w724196 : ∑ r : Fin (w555703 F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (w555703 F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (w555703 F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, w270753] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := w795580 p; omega), zero_mul]
  have h := w577951 hFG hδ (fun r i => c (i, r)) w724196
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem w149122 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (b : w889322 M) {n e : ℕ}
    (he : w555703 F G * n ≤ e) : (w555703 F G : ℝ) * w322504.w553964 (b n) ≤ w322504.w553964 (w939071 F G (w555703 F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [w207618, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := w270753 (fun p : Fin n × Fin (w555703 F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (w555703 F G), w165934 (X ^ (r : ℕ)) (w555703 F G * (n - 1) + 1) e * w244730 F G (w555703 F G) n =
      w270753 (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    w884667 _ (fun i => Nat.lt_succ_of_le (w376508 i.2)) e
  have hle : (v747052.Sub.v361912 fun _ : Fin (w555703 F G) => b n).map T ≤ w939071 F G (w555703 F G) b e := by
    rw [v747052.Sub.v186788]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
    have hx' := v747052.Sub.v089462.1 hx
    have hsplit : v089970 M.W T x = ∑ r : Fin (w555703 F G),
        v089970 M.W (w165934 (X ^ (r : ℕ)) (w555703 F G * (n - 1) + 1) e * w244730 F G (w555703 F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, w830422, Finset.sum_apply, w270753, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have w795580 : (X ^ (r : ℕ) : K[X]).natDegree + (w555703 F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : w555703 F G * (n - 1) + w555703 F G = w555703 F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (w244730 F G (w555703 F G) n)).map (w165934 (X ^ (r : ℕ)) (w555703 F G * (n - 1) + 1) e) ≤
        w939071 F G (w555703 F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le w795580 le_rfl))
    refine v747052.Sub.v186788.1 hsub ?_
    rw [v747052.Sub.v708928]
    exact v747052.Sub.v501117.2 ⟨_, hx' r, rfl⟩
  have w441061 : v747052.Sub.v663963 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    w262186 fun c hc => w684109 hFG hδ he c hc
  have hlg := w322504.w361357 T (v747052.Sub.v361912 fun _ : Fin (w555703 F G) => b n)
  rw [w441061, inf_bot_eq, w322504.w629957, add_zero, w322504.w476142] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact w322504.w367611.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {F G : K[X]} {𝔟 : w657597 M}

theorem w859442 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) :
    (w374343 F G (w555703 F G) 𝔟).w015542 ∧ (w374343 F G (w555703 F G) 𝔟).v857391 = 𝔟.v857391 ∧
      ∀ e, w939071 F G (w555703 F G) 𝔟.b e ≤ (w374343 F G (w555703 F G) 𝔟).b e := by
  have w426728 : 0 ≤ 𝔟.v857391 := by
    rw [← 𝔟.w453610 (w420380 (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have w375690 : ∀ n : ℕ, (n : ℝ) * 𝔟.v857391 - w322504.w553964 (𝔟.b n) ≤ 𝔟.v201174 := fun n => le_ciSup w028456 n
  have w522544 : (0 : ℝ) ≤ w555703 F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := w657597.w602428 (w753617 F G (w555703 F G) 𝔟.b) 𝔟.v857391
    (w555703 F G * (𝔟.v201174 + 𝔟.v857391))
    (fun s e => (w322504.w367611.monotone (w810258 hFG hδ 𝔟 s e)).trans
      (𝔟.w453610 (w420380 _)).le)
    (fun e => by
      have hq := w149122 hFG hδ 𝔟.b (Nat.mul_div_le e (w555703 F G))
      have hd := w375690 (e / w555703 F G)
      have hlt : (e : ℝ) < w555703 F G * ((e / w555703 F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd w522544, mul_le_mul_of_nonneg_right hlt.le w426728])
  exact ⟨h1, h2, h4⟩

theorem w265737 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) :
    (w374343 F G (w555703 F G) 𝔟).w015542 :=
  (w859442 hFG hδ w028456).1

theorem w344892 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) :
    (w374343 F G (w555703 F G) 𝔟).v857391 = 𝔟.v857391 :=
  (w859442 hFG hδ w028456).2.1

theorem w156196 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) (s : OnePoint K) :
    (w374343 F G (w555703 F G) 𝔟).v892529 (v749107 s) = 𝔟.v892529 (v749107 (w689577 F G s)) := by
  obtain ⟨-, hrk, hle⟩ := w859442 hFG hδ w028456
  have w112245 : 𝔟.v892529 (v749107 (w689577 F G s)) ≤ (w374343 F G (w555703 F G) 𝔟).v892529 (v749107 s) := by
    refine iSup_le fun n => (w329473 hFG hδ 𝔟 s n).trans
      ((v747052.Sub.v146988 _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((w374343 F G (w555703 F G) 𝔟).b e).map (w781849 (v749107 s) e)) _
  have heq : w322504.w553964 ((w374343 F G (w555703 F G) 𝔟).v892529 (v749107 s)) = w322504.w553964 (𝔟.v892529 (v749107 (w689577 F G s))) := by
    rw [w657597.w453610 _ (w420380 _), w657597.w453610 _ (w420380 _), hrk]
  by_contra w713276
  exact (w322504.w367611 (lt_of_le_of_ne w112245 (Ne.symm w713276))).ne heq.symm

theorem w789552 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) :
    (w374343 F G (w555703 F G) 𝔟).v201174 ≤ w555703 F G * 𝔟.v201174 := by
  obtain ⟨-, hrk, hle⟩ := w859442 hFG hδ w028456
  have w522544 : (0 : ℝ) ≤ w555703 F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((w374343 F G (w555703 F G) 𝔟).w934474 (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : w322504.w553964 (w939071 F G (w555703 F G) 𝔟.b (w555703 F G * e)) ≤
      w322504.w553964 ((w374343 F G (w555703 F G) 𝔟).b (w555703 F G * e)) := w322504.w367611.monotone (hle _)
  have h2 := w149122 hFG hδ 𝔟.b (le_refl (w555703 F G * e))
  have h3 : (e : ℝ) * 𝔟.v857391 - w322504.w553964 (𝔟.b e) ≤ 𝔟.v201174 := le_ciSup w028456 e
  have h4 := mul_le_mul_of_nonneg_left h3 w522544
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end w920300.w209100
