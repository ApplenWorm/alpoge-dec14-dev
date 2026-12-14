module
public import P.M82874
public import P.M47271
public import P.M14253
public import P.M51909
public import P.M10057
public import P.M33863
public import P.M86313
public import P.M48617
public import P.M38963

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w902274

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w883580.Cone w920300.v307400

def w061016 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : w561867 Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  w372404 (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def w138419 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : w561867 Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (x : OnePoint (w637941 P)) :
    (w.A.res P).M.F :=
  (w.core P).v133105 (w061016 w P h7 n e st σ' E (Function.invFun (v343061 (P : ℕ)) x))

theorem w335932 {σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem w173904 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (h : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (v : ℤ) :
    w372404 S n a c E₁ E₂ (w357961.w080701.w502244.v272779 p v) =
      w255659 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ := by
  rw [w896503 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem w692343 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} (hW : w356041) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : w561867 Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, w849085 n (st α)) (w618899 : w535324 e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (w054308 : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (w733617 : (σ' : ℝ) ≤ lo) (w293437 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (((k : ℝ≥0) * σ')⁻¹ • v812354 p (w357961.w080701.w502244.v259673 p ν) (fun v => w372404 S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (w357961.w080701.w502244.v272779 p s)) (w851296 W V) ≤
      w530770 (v896483 S n (fun _ => b) E) (w851296 W V) := by
  classical
  obtain ⟨huniv, w713276⟩ := w335932 e
  set a := st (e.up ()) with w112074
  set c := st (e.lo ()) with w215133
  set E₁ : w131897 → ZMod (p ^ n) := fun ω => E ω (e.up ()) with w371426
  set E₂ : w131897 → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with w463963
  set N := w357961.w080701.w502244.v259673 p ν with hN
  have w704217 : w369767 (v908891 E₁ E₂) := w357961.w080701.w188164.w644385 (E := fun α ω => E ω α) hE w713276
  have w624311 : N.card = k := w357961.w080701.w502244.w612760 w054308
  have w809222 : 3 ≤ N.card := w624311 ▸ hk
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w732630 : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : w849085 n a := hst _
  have hc : w849085 n c := hst _
  have hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(w618899 () i μ).1, (w618899 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := w618899 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have w350689 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [w624311]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ w532320]
        nlinarith
      · nlinarith
  have w512847 : Indep (v908891 E₁ E₂) (fun _ : w131897 => ()) := v724198.w873154 w704217.1
  have hy : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => v887503.w918122 _
  have hs := w920300.w502244.w496031 S hW ha hc hac σ' w809222 hd w704217 w512847 hy (w357961.w080701.w502244.v272779 p s)
  simp only [w903466.w360789, w714229.w971349] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [w624311]]
  have w037248 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have w084550 : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have w890153 : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ w037248, one_mul]
  rw [w890153]
  set sh := w518974 N.card (σ' • a) (σ' • c) with w800729
  have w910096 : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨w872062, hC'', w929502⟩ := w305275 (N := N) hW (w747117.w491507 ha σ') (w747117.w491507 hc σ')
    w910096 w809222 hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => w883580.v036057 p ((σ' • a) m - sh m) with w420906
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => w883580.v036057 p ((σ' • c) m + sh m) with w134619
  have w831488 : w372404 S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (w357961.w080701.w502244.v272779 p s) =
      w372404 S n A'' C'' E₁ E₂ (w357961.w080701.w502244.v272779 p s) :=
    w569116.w233096 S (fun i μ hμ => by simp [w420906, w883580.v036057, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [w134619, w883580.v036057, Set.indicator_of_mem hμ]) _
  have hX : w369767 (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (w695525.w089268 w704217 (s : ZMod (p ^ n))).v206528
  rw [w831488, w173904 S w872062 hC'' (fun m μ hμ => (w929502 m μ hμ).2) w704217 s, w903466.w658576,
    ← w524991 S w872062 _ hX, ← w524991 S hC'' _ w704217.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with w549568
  have w495259 : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair w713276, w713276, w713276.symm,
      Matrix.one_apply]
  have w266278 : v896483 S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      w255659 S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n (σ'⁻¹ • C'') E₂ := by
    rw [v896483, huniv, w352282.w853008 w713276]
    congr 1
    · simp only [w549568, ite_true]
      congr 1
      funext ω
      exact (w495259 ω).1
    · simp only [w549568, w713276.symm, ite_false]
      congr 1
      funext ω
      exact (w495259 ω).2
  have w633752 : ∀ α, w849085 n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [w549568, h, ite_true]; exact w747117.w491507 w872062 _
    · simp only [w549568, h, ite_false]; exact w747117.w491507 hC'' _
  have w469651 : ∀ (f : ℝ → ℝ≥0) μ, w883580.v036057 p f μ ≤ f μ := fun f μ => by
    unfold w883580.v036057
    exact Set.indicator_le_self _ _ μ
  have w346004 : 0 < σ' := pos_iff_ne_zero.2 w084550
  have w630672 : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have w974735 : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ w346004]
      refine (w469651 _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [w549568, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact w974735.trans (hle _ m μ)
    · simp only [w549568, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ w357961.w560388.v383305 p
      · exact le_trans (mul_le_mul_of_nonneg_left (w929502 m μ hμ).1 (by positivity)) w974735
      · simp [w134619, w883580.v036057, Set.indicator_of_notMem hμ]
  have w557112 : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ w713276]
    simp
  rw [← w266278]
  exact w920300.v476208.w506749 S w633752 hb w630672 g w557112 hE hV

theorem w116669 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) :
    w369767 (v908891 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem w085075 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem w699145 {p n : ℕ} [Fact p.Prime] {A B : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 A B)) : w369767 A :=
  h.comp (w904530 (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem w634123 {p n : ℕ} [Fact p.Prime] {A B : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 A B)) : w369767 B :=
  h.comp (w904530 (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem w703290 {σ : Type} (e : w561867 Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem w653939 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (h : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (v : ℤ) :
    w372404 S n a c E₁ E₂ (w357961.w080701.w502244.v272779 p v) =
      w255659 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ := by
  rw [w896503 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem w776098 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : w561867 Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, w849085 n (st α))
    (w618899 : w535324 e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω α => E α ω) :
    (∀ v, w138419 w P h7 n e st σ' E (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      σ' • (w.v439092 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.v439092 P n (st (e.lo ())) (E (e.lo ())))) ∧
    w926984 (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) (w138419 w P h7 n e st σ' E)
        (((s : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      (w.core P).v133105 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν) (w061016 w P h7 n e st σ' E) (w357961.w080701.w502244.v272779 P s)) := by
  have w655835 : w369767 (v908891 (E (e.up ())) (E (e.lo ()))) := w116669 hE (w703290 e)
  have hsa : w849085 n (σ' • st (e.up ())) := w085075 (hst _) σ'
  have w890153 : w849085 n (σ' • st (e.lo ())) := w085075 (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (w618899 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) = v343061 (P : ℕ) (w357961.w080701.w502244.v272779 P (ν v)) :=
      (w357961.w080701.w502244.w607395 (ν v)).symm
    simp only [w138419]
    rw [hr, Function.leftInverse_invFun (v343061 (P : ℕ)).injective]
    simp only [w061016]
    rw [w653939 (w.sys P h7) hsa w890153 hint w655835 (ν v)]
    have hu1 : w369767 (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      w699145 (w357961.w080701.w695525.w089268 w655835 _)
    have hu2 : w369767 (E (e.lo ())) := w634123 w655835
    rw [w524991 (w.sys P h7) (hst _) σ' hu1, w524991 (w.sys P h7) (hst _) σ' hu2, ← w903466.w658576,
      Core.w460046, Core.w046540]
    simp only [w178017.v439092, h7, dite_true]
  · simp only [w357961.w080701.v812354, Core.v133105]
    rw [← w761758]
    congr 1
    rw [w357961.w080701.w502244.v259673, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem w286360 (c : ℕ) (hc : 1 ≤ c) (sc : w816080) (g : w566519) (hR : w111917 c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (w602379 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (w700731 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (w198784 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : v477383.w318935 ν (s, 1)) (w944985 : (|s| : ℝ) ≤ H) :
    sc.ω.w953472 (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, w874779, w691213, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have w813904 : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) w691213)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.w694196 P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have w351038 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w752295 : (k : ℝ) ≤ sc.T := w602379.trans w351038
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, w573381⟩
    exact hs.2 v (by rw [w573381]; ring)
  have w055025 : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v w573381
    rw [hN, Finset.mem_image] at w573381
    obtain ⟨u, _, rfl⟩ := w573381
    exact_mod_cast w198784 u
  have hM := w301520 sc.ω hH w055025 hsN (by exact_mod_cast w944985)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.w126749
  have w768201 : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.w935568
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.w659948
  have w437587 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have w463900 : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have w823810 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ w437587]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 w463900 w823810 (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (v052466.w953472.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v w401429 => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) w401429
    exact hs.2 v (by rw [this]; ring)


end w920300.w902274
