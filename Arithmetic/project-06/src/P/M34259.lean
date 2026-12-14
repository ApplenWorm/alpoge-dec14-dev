import P.M38878
import P.M63757
import P.M05968

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900

namespace w183993
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w837436 {L : Type} (v : v973332 fun _ : L => m + 1) : w269440 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w269440]
  field_simp
  ring

theorem w383424 (a : v174850 fun _ : w056039 ι φ s => m + 1) :
    v957260 p (w183838 (m + 1) k τ) a * (p : ℝ) ^ m = w544844 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260, w544844]
  | add a b ha hb => rw [w763942, add_mul, ha, hb, w544844, w544844, w544844, map_add, Nat.cast_add]
  | single v c =>
    have e : w183838 (m + 1) k τ v.1.1 = w562748 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [w183838, w562748]
    rw [w270500.w221478, w544844, Finsupp.weight_single, mul_assoc, mul_assoc, w837436, e, smul_eq_mul]
    push_cast
    rfl

theorem w321457 {N : ℕ} {F : v129527 K fun _ : w056039 ι φ s => m + 1} :
    F ∈ w713174 p K (m + 1) k τ N ↔ F ∈ w271546 p _ K (w183838 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show w544844 p (m + 1) k τ a ≤ N ↔ v957260 p _ a ≤ _
  rw [le_div_iff₀ hp, w383424, Nat.cast_le]

theorem w104432 {N : ℕ} {T : v129527 K fun _ : w056039 ι φ s => m + 1} (h : T ∈ w067364 p K (m + 1) k τ N) :
    w754557 K (m + 1) m.succ_pos T ∈ w713174 p K (m + 1) k τ N := by
  classical
  have key := (w548559.w178168 K fun v : v973332 (fun _ : w056039 ι φ s => m + 1) =>
      ((w562748 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).v912193 (w548559.w789809 _)
    (fun v => ((w562748 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => w754557 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [w754557, aeval_X]
      split_ifs
      · exact w548559.w957124 _ (Int.natCast_nonneg _) (w548559.w560912.one _)
      · exact w548559.w901833 _ v)
    fun a ha => by rw [w548559.w891024]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => w754557 K (m + 1) m.succ_pos (X v)) T = w754557 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := w548559.w731466.1 (e ▸ key) a ha
  rw [w548559.w891024] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def v258391 (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem w260989 {x : ℝ} {B : v129527 K fun _ : κ => m + 1} (h : B ∈ w360719 p _ K 1 1 ⊓ w271546 p _ K 1 x) :
    ev K _ (fun i => w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      w360719 p _ K (w502878 (v258391 κ)) 1 ⊓ w271546 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨w576900.v797687 _ fun a ha => ?_, w270500.w435199 (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, w548559.w265716 (w039200 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (v258391 κ) (0 : w300491 p _ K))
        (if y ∈ v258391 κ then -1 else 0) m (w317477 p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := w651624 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (v258391 κ) (0 : w300491 p _ K) y
        (Nat.lt_succ_self m)
      simpa [w300491.map] using this
    have h1 := w270500.w368468 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).v712382 (by simp [v258391])) a
    rw [w540329, AlgHom.id_apply] at h1
    exact w910113.2 fun b hb => (w910113.1 h.1 a ha).trans (w910113.1 h1 b hb)
  · exact ((w278581 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (w278581 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).v712382 (by simp)

theorem w188078 {b : w300491 p κ (v129527 K fun _ : w056039 ι φ s => m + 1)}
    {r : w300491 p (w844196 κ φ s) (v129527 K fun _ : w056039 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ w713174 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : v174850 (fun _ : w056039 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ w067364 p K (m + 1) k τ (e i * p ^ j))
    (a : v174850 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : v129527 K fun _ : w056039 ι φ s => m + 1) (a' : v174850 fun _ : w844196 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (w754557 K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        w754557 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ w067364 p K (m + 1) k τ N ∧ v957260 p 1 a' = v957260 p (w502878 (v258391 κ)) a ∧
      (N : ℝ) ≤ c * v957260 p 1 a * (p : ℝ) ^ m ∧
      β ∈ w271546 p _ K (w183838 (m + 1) k τ) (m * v957260 p 1 a) ∧ β ∈ w271546 p _ K 1 (m * v957260 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : w056039 ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : v129527 K fun _ : w056039 ι φ s => m + 1) ∈ w271546 p _ K ω x :=
    fun ω x hx => w288042 hx (by simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : w844196 κ φ s => m + 1) r (monomial 0 1) ∈ w067364 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : v174850 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [v957260], by simp [v957260], one _ (by simp [v957260]), one _ (by simp [v957260])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := hx
    obtain ⟨N', β', a'', f1, f2, w207706, w816711, w337210, w182488⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, w573381, rfl⟩ := w367133 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 w573381))
    · rw [w763942, w763942, w694113, w207706]
    · rw [w763942, Nat.cast_add]
      linarith
    · rw [w763942, mul_add]
      exact w294710 w574061 w337210
    · rw [w763942, mul_add]
      exact w294710 w727708 w182488
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := w837436 (p := p) v
    have h0 := (w267481 (p := p) v).le
    simp only [w270500.w221478 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : v129527 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, w695311]
    generalize w573381 : w269440 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := w321457.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [v957260, w502878, v258391],
        by rw [Nat.cast_zero]; positivity, h1,
        w606670.2 fun z hz => le_trans (le_of_eq ?_) (w606670.1 h1 z hz)⟩
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : v973332 fun _ : w844196 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have w784294 : ev K (fun _ : w844196 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : v129527 K fun _ : w844196 κ φ s => m + 1) = X w from rfl, w695311, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [w784294, mul_one]; rfl, w784294 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [w270500.w221478, ← w573381]
        simp [w502878, v258391, w269440, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end w183993
open w183993

theorem w599541 (hH : w737806) (hΦ : w811319) (hB : w161995) (hP : w299121) (hR : w751055) : w776283 := by
  classical
  intro ι κ φ _ _ _ n s k hn w905775 τ ρ u p _ hτ hρ
  rintro _ ⟨B, w536209, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (w080701.w702044 p)
  have w721806 := fun l => w118186.w002612 (m + 1) k τ l (hτ l).2
  obtain ⟨dA, w312707⟩ := (hΦ ι φ (m + 1) s k hn τ p (w080701.w702044 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (w606670.2 fun a ha => (w946431 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (w721806 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (Nat.cast_nonneg _))
        simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := w188078 (r := w307856 (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (w118186.w579234 _ (ρ i) _ w721806).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (w080701.w702044 p) (w110935 (w927159 (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have w654594 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ w438915 (m + 1) k := by
    have w857491 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := w857491 4 (by norm_num)
    have h3 := w857491 3 (by norm_num)
    have h4 := w857491 1 (by norm_num)
    rw [w438915, w582906]
    nlinarith
  have w641148 : 2 * k ≤ w093005 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [w093005]
    omega
  generalize w049056 (s := s) (φ := φ) p (w080701.w702044 p) (m + 1) k τ = Φ at dA w312707 phi ⊢
  generalize hz : (Sum.elim (fun i => w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (m + 1)
    (w110935 (w927159 (m + 1) k τ) (ρ i))) fun i => WittVector.map (w754557 (w080701.w702044 p) (m + 1) m.succ_pos).toRingHom
      (w307856 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (w080701.w702044 p) _ (w465968 p (m + 1) ρ) B) = ev (w080701.w702044 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (w080701.w702044 p) _ (fun i => w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inl i) *
        w317477 p (fun _ : κ ⊕ κ => m + 1) (w080701.w702044 p) (.inr i)) B) := by
    rw [w968919, w968919]
    refine DFunLike.congr_fun (w480998 fun i => ?_) B
    have t := fun y => w920867 (K := w080701.w702044 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := w548559.w763967.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (w768393 p (w080701.w702044 p) (m + 1)) (hom (s := s) (w927159 (m + 1) k τ) (w110935 (w927159 (m + 1) k τ) (ρ i)) (ρ i))) :=
      w548559.w763967.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [w300491.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ∧ v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k) (X * Φ A) ∈
        w783971 p _ (m + 1) (w093005 k) (w307856 (s := s) p (m + 1) k τ ρ u) * w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ)) :=
    ⟨(w271546 p _ _ (w183838 (m + 1) k τ) (w438915 (m + 1) k) ⊓ (w783971 p _ (m + 1) (w093005 k) (w307856 (s := s) p (m + 1) k τ ρ u) *
      w271546 p _ _ 1 (2 * (w438915 (m + 1) k : ℝ))).comap ({
        toFun := v931748 p _ (m + 1) k hn τ (w438915 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[w080701.w702044 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← w512847, e]
  refine w576900.v797687 _ fun a ha => ?_
  have lo := w910113.1 (w260989 w536209).1 a ha
  have hi := w606670.1 (w260989 w536209).2 a ha
  obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 w033666).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have w570428 := mul_le_mul_of_nonneg_left hi m0
  have w812146 := (Nat.cast_le (α := ℝ)).2 w654594
  have w087246 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have w105579 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 w570428 w812146 dA w312707 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * w438915 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ w438915 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have w074350 : (N' : ℝ) / (p : ℝ) ^ m = w438915 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w247127 := w104432 e2
  have w187560 : β * Φ A ∈ w271546 p _ _ (w183838 (m + 1) k τ) (N' / (p : ℝ) ^ m) := w288042 (by linarith) (w294710 w574061 dA)
  rw [w512847, e1, mul_assoc]
  refine ⟨w288042 (by linarith) (w294710 (w321457.1 w247127) w187560), ?_⟩
  rw [v931748, Nat.add_sub_cancel, hN', (law N N' _ _).1 w247127 (w321457.2 w187560), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨w910113.2 fun x hx => ?_, w606670.2 fun x hx => ?_⟩, rfl⟩
    (w288042 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (w294710 w727708 w312707)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), w694113]
    refine ((w946431 (fun l => ?_) a).trans hi).trans (by exact_mod_cast w641148)
    unfold w502878
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem w591528 : w268350 := fun hH hΦ hB _ hP hR => w599541 hH hΦ hB hP hR

end w439130.E.w735106
