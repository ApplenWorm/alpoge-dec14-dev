module
public import P.M48473

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

private def w850655 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.w990750 k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * w850655 t y j : ℤ) :
      ZMod (L.w990750 (L.n - (j + 1)))).val

private theorem w199870 (top : w131897 → ℤ) (ω : w131897) (j : ℕ) :
    L.w698976 top j ω = L.w850655 (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [w698976, w850655, ih, w136914]

private theorem w160143 (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.w990750 k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.w850655 t y j = L.w850655 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [w850655, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem w762289 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.w990750 k)) {k : ℕ} (hk : k < L.n) :
    L.w850655 t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.w850655 t y (L.n - (k + 1)) : ℤ) : ZMod (L.w990750 k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem w592580 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.w990750 k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.w850655 t y (L.n - k) ∧ L.w850655 t y (L.n - k) < L.w990750 k := by
  rw [L.w762289 t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem w585396 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.w990750 k)) {k : ℕ} (hk : k < L.n) :
    ((L.w850655 t y (L.n - k) : ℤ) : ZMod (L.w990750 k)) =
      y k + (L.q₀ : ZMod (L.w990750 k)) * ((L.w850655 t y (L.n - (k + 1)) : ℤ) : ZMod (L.w990750 k)) := by
  rw [L.w762289 t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev w089809 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def w553143 (ω : w131897) : L.w089809 := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))

private def w947387 (x : (k : Fin L.n) → ZMod (L.w990750 k)) : ∀ k : ℕ, ZMod (L.w990750 k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def v054334 (t : L.w089809) : L.w089809 :=
  ((fun k : Fin L.n => ((L.w850655 0 (L.w947387 t.1) (L.n - k) : ℤ) : ZMod (L.w990750 k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem w406033 : Function.Injective L.v054334 := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [v054334, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.w850655 0 (L.w947387 x) (L.n - k) = L.w850655 0 (L.w947387 x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.w592580 0 (L.w947387 x) k.2
    obtain ⟨w918091, w860464⟩ := L.w592580 0 (L.w947387 x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt w918091 w860464] at e
  have w415429 : ∀ k : Fin L.n,
      L.w850655 0 (L.w947387 x) (L.n - (k + 1)) = L.w850655 0 (L.w947387 x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.w585396 0 (L.w947387 x) k.2, L.w585396 0 (L.w947387 x') k.2, w415429 k] at e
  have e' := add_right_cancel e
  simpa [w947387, k.2] using e'

private theorem v707503 (top : w131897 → ℤ) {i : ℕ} (hi : i < L.n) (ω : w131897) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.w990750 i)).val := by
  simp only [small, L.w199870]
  exact L.w762289 (top ω) (fun k => L.X k ω) hi

private theorem w025107 (top : w131897 → ℤ) {i : ℕ} (hi : i < L.n) (ω : w131897) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.w990750 i := by
  simp only [small, L.w199870]
  exact L.w592580 _ _ hi

private theorem w222780 (top : w131897 → ℤ) (ω : w131897) : L.small top L.n ω = top ω := by
  simp [small, w698976]

private theorem w524460 (ω : w131897) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (w136914 L.R) i ω = w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω = L.small (w136914 L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have w999132 : k = L.n := by omega
    subst w999132
    simp [w222780]
  | succ d ih =>
    intro k hd hk hno
    have w999132 : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 w264240 => hno i (by omega) w264240)
    have hw := hno k le_rfl w999132
    obtain ⟨-, w763129⟩ := L.w025107 (w136914 L.R) w999132 ω
    have hR : 0 ≤ w136914 L.R ω := by unfold w136914; positivity
    have w462571 : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have w350021 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω = L.small (w136914 L.R) k ω := by
      rw [hw, w462571, ← h1]
      simp only [w136914]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.w990750 k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.v707503 _ w999132, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨w350021, ha0⟩

private theorem w068157 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem w370327 (s : Finset ℕ) (A : ℕ → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, v780494 (A i) := by
  unfold v780494
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem w634444 {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.w990750 (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.w990750 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [w990750, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.w773154]

private theorem v603401 {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.w990750 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [w990750, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.w903563, L.w773154]

private theorem w183014 {i : ℕ} (hi : i < L.n) (ω : w131897) :
    L.small (w136914 L.R) i ω = w136914 (v156606 (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω)) ω := by
  rw [L.v707503 _ hi]
  simp only [w136914, v156606]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem w070548 {i : ℕ} (hi : i < L.n) :
    v780494 (fun ω => L.small (w136914 L.R) i ω ≠ w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have w494636 : w369767 fun ω => e (L.w553143 ω) := w063112.w523873 L.w405995 e
  obtain ⟨w598021, -, hind⟩ :=
    (w250976 (E := fun ω => (e (L.w553143 ω)).1) (E' := fun ω => (e (L.w553143 ω)).2)).mp w494636
  set V : w131897 → ℤ := fun ω => (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω with hV
  have hF : w704569 V (fun ω => (e (L.w553143 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.w199870]
    rw [show w136914 L.R ω = w136914 L.R ω' by simp only [w136914, hR]]
    apply L.w160143 _ (by omega)
    intro m hm1 w304552
    exact congrFun h1 ⟨⟨m, w304552⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have w816236 : w369767 (L.X i) := w598021
  have w418712 : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.w990750 i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have w000881 : (fun ω => L.small (w136914 L.R) i ω ≠ w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) =
      fun ω => w136914 (v156606 (L.X i) V) ω ≠ w136914 (L.X i) ω + V ω := by
    funext ω
    rw [L.w183014 hi ω]
  rw [w000881]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | w112245
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.w990750 (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.w025107 (w136914 L.R) hlt ω
      have w918091 : (0 : ℝ) ≤ (L.small (w136914 L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have w860464 : (L.small (w136914 L.R) (i + 1) ω : ℝ) ≤ ((L.w990750 (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at w860464 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) w918091)]
      exact mul_le_mul_of_nonneg_left w860464 (by positivity)
    refine (w401992 w816236 w418712 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.w634444 hlt
  · have w660186 : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [w660186, L.w222780]
      have h0 : (0 : ℝ) ≤ (w136914 L.R ω : ℝ) := by unfold w136914; positivity
      have h1 : (w136914 L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold w136914
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (w401992 w816236 w418712 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.v603401 w660186

theorem w244146 : ∃ γ : w328301,
    (∀ k < L.n, w205776 γ (L.X k) = w398963 (L.w990750 k) (L.small (fun _ => 0) k)) ∧ w205776 γ L.R = L.R ∧
      w205776 γ L.Z = L.Z ∧ (∀ j < L.N, w205776 γ (L.w007812 j) = L.w007812 j ∧ w205776 γ (L.w065886 j) = L.w065886 j) ∧
      ∀ k < L.n, v780494 (fun ω => w136914 (w205776 γ (v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω)) ω ≠
        L.small (w136914 L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.w089809 ≃ L.w089809 := Equiv.ofBijective L.v054334 L.w406033.bijective_of_finite
  have hU : w369767 fun ω => e (L.w553143 ω) := w063112.w523873 L.w405995 e
  obtain ⟨γ, hγ⟩ := conj' L.w405995.1 hU.1 (w063112.w664926 L.w405995 hU)
  have hc : ∀ ω, L.w553143 (γ.1.symm ω) = L.v054334 (L.w553143 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, w205776 γ (L.X k) = w398963 (L.w990750 k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.w089809 => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.w990750 k))
    refine h1.trans ?_
    change ((L.w850655 0 (L.w947387 (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.w990750 k)) = _
    congr 1
    simp only [small, L.w199870]
    exact L.w160143 0 (by omega) (fun m _ w304552 => by simp [w947387, w304552])
  have hR : w205776 γ L.R = L.R := funext fun ω => congrArg (fun t : L.w089809 => t.2.2.1) (hc ω)
  have w512847 : w205776 γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.w089809 => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, w205776 γ (L.w007812 j) = L.w007812 j ∧ w205776 γ (L.w065886 j) = L.w065886 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.w089809 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.w089809 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, w512847, hcop, ?_⟩
  intro k hk
  have w926297 : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (w136914 L.R) i ω = w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) →
      w136914 (w205776 γ (v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω)) ω = L.small (w136914 L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.w524460 ω (L.n - k) k rfl hk.le hno
    have w123109 : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.w990750 k)) :=
      congrFun (hX k hk) ω
    have w974540 : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨w334803, w887293⟩ := L.w025107 (w136914 L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R (γ.1.symm ω) : ℤ) : ZMod (L.w990750 k))).val : ℕ) : ℤ)) = _
    rw [w123109, show w136914 L.R (γ.1.symm ω) = w136914 L.R ω by simp only [w136914, w974540], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt w334803 w887293]
  calc v780494 (fun ω => w136914 (w205776 γ (v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω)) ω ≠
        L.small (w136914 L.R) k ω)
      ≤ v780494 (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (w136914 L.R) i ω ≠ w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) := by
        apply w068157
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (w926297 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, v780494 (fun ω =>
          L.small (w136914 L.R) i ω ≠ w136914 (L.X i) ω + (L.q₀ : ℤ) * L.small (w136914 L.R) (i + 1) ω) :=
        w370327 _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.w070548 (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end w169977
end w883580
