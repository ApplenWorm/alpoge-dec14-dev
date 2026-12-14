module

public import P.M56023
public import P.M31066

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

private def w606036 (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => w136914 b (w909024 b (G.w990750 (G.n - (j + 1)))
      (w136914 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * w606036 t y j))

private theorem w440504 (top : w131897 → 𝓞 L) (ω : w131897) (j : ℕ) :
    G.w698976 top j ω = G.w606036 (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [w698976, w606036, ih]

private theorem w085597 (t : 𝓞 L) {y y' : ∀ k : ℕ, w778835 D (G.w990750 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.w606036 t y j = G.w606036 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [w606036, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem w178777 (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) {k : ℕ} (hk : k < G.n) :
    G.w606036 t y (G.n - k) =
      w136914 b (w909024 b (G.w990750 k) (w136914 b (y k) + G.π k * G.w606036 t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem w988369 (t : 𝓞 L) (y : ∀ k : ℕ, w778835 D (G.w990750 k)) {k : ℕ} (hk : k < G.n) :
    w909024 b (G.w990750 k) (G.w606036 t y (G.n - k)) =
      y k + w909024 b (G.w990750 k) (G.π k * G.w606036 t y (G.n - (k + 1))) := by
  rw [G.w178777 t y hk, w147857, w575385, w147857]

private abbrev w924757 : Type :=
  ((k : Fin G.n) → w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × w778835 D G.B₀ ×
    w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × w778835 D G.B₀)

private def w317342 (ω : w131897) : G.w924757 :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))

private def w299406 (x : (k : Fin G.n) → w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, w778835 D (G.w990750 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def w382898 (t : G.w924757) : G.w924757 :=
  ((fun k : Fin G.n => w909024 b (G.w990750 k) (G.w606036 0 (G.w299406 t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem w952255 : Function.Injective G.w382898 := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [w382898, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.w606036 0 (G.w299406 x) (G.n - k) = G.w606036 0 (G.w299406 x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.w178777 0 _ k.2, w147857] at e ⊢
    rw [e]
  have w415429 : ∀ k : Fin G.n,
      G.w606036 0 (G.w299406 x) (G.n - (k + 1)) = G.w606036 0 (G.w299406 x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.w988369 0 (G.w299406 x) k.2, G.w988369 0 (G.w299406 x') k.2, w415429 k] at e
  have e' := add_right_cancel e
  simpa [w299406, k.2] using e'

private theorem w886730 (T : w131897 → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : w131897) :
    G.small T i ω = w136914 b (w909024 b (G.w990750 i) (w136914 b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.w440504]
  exact G.w178777 (T ω) (fun k => G.X k ω) hi

private theorem w697427 (T : w131897 → 𝓞 L) (ω : w131897) : G.small T G.n ω = T ω := by
  show G.w698976 T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem w154975 (T : w131897 → 𝓞 L) (ω : w131897) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = w136914 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small T i ω =
        w136914 b (G.X i ω) + G.π i * G.small T (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.v911147 k * T ω = G.small T k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have w999132 : k = G.n := by omega
    subst w999132
    rw [G.w697427, G.w697427]
    simp [v911147]
  | succ d ih =>
    intro k hd hk hno
    have w999132 : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 w264240 => hno i (by omega) w264240)
    obtain ⟨hw0, w447218⟩ := hno k le_rfl w999132
    have hPi : G.v911147 k = G.π k * G.v911147 (k + 1) := Finset.prod_eq_prod_Ico_succ_bot w999132 _
    rw [hw0, w447218, ← h1, hPi]
    ring

private theorem w851837 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem w483463 (s : Finset ℕ) (A : ℕ → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, v780494 (A i) := by
  unfold v780494
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem w540753 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  unfold v780494
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem w405657 (T : w131897 → 𝓞 L)
    (hT : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.w007812 j ω = G.w007812 j ω') → T ω = T ω')
    (w789912 : ∀ ω, w154501 b (T ω) < G.w005243) {i : ℕ} (hi : i < G.n) :
    v780494 (fun ω => G.small T i ω ≠ w136914 b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (w778835 D G.B₀ × w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × w778835 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have w494636 : w369767 fun ω => e (G.w317342 ω) := w063112.w523873 G.w405995 e
  obtain ⟨w598021, -, hind⟩ :=
    (w250976 (E := fun ω => (e (G.w317342 ω)).1) (E' := fun ω => (e (G.w317342 ω)).2)).mp w494636
  have hF : w704569 (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.w317342 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    have h3 := congrArg (fun p => p.2.2.2) h
    have hC : ∀ j < G.N, G.w007812 j ω = G.w007812 j ω' := fun j hj => congrArg Prod.fst (congrFun h3 ⟨j, hj⟩)
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.w440504]
    rw [hT ω ω' hR hC]
    apply G.w085597 _ (by omega)
    intro m hm1 w304552
    exact congrFun h1 ⟨⟨m, w304552⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have w816236 : w369767 (G.X i) := w598021
  have w418712 : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have w000881 : (fun ω => G.small T i ω ≠ w136914 b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => w136914 b (w251105 b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        w136914 b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.w886730 T hi ω, w575385, w147857]
    try rfl
  rw [w000881]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.w990750 i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have w643909 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have w612669 : 0 ≤ G.w212115 := by linarith [G.w992280]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (w154501 b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.w212115 * K * (G.u : ℝ) ≤ (G.w990750 i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | w112245
    · refine ⟨(G.w990750 (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.w886730 T hlt ω]
        exact_mod_cast (w861661 b _).le
      · have w624311 : (G.u : ℝ) * (G.u : ℝ) * (G.w990750 (i + 1) : ℝ) = (G.w990750 i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [w990750, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.w212115 ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.w212115 * (G.w990750 (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.w212115) * ((G.u : ℝ) * (G.w990750 (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.w990750 (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.w990750 i : ℝ) := by rw [← w624311]; ring
    · have w660186 : i + 1 = G.n := by omega
      refine ⟨(G.w005243 : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [w660186, G.w697427]
        exact_mod_cast (w789912 ω).le
      · have w624311 : (G.w990750 i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [w990750, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.w212115 * (G.w005243 : ℝ) ≤ (G.B₀ : ℝ) := G.w761746
        rw [w624311]
        calc c ^ 4 * G.w212115 * (G.w005243 : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.w212115 * (G.w005243 : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, w154501 b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.w212115 * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (w154501 b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * w154501 b (G.small T (i + 1) ω) :=
          G.law.w387984 _ _
      _ ≤ c ^ 3 * G.w212115 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.w671160 i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 w612669)
  refine (w155340 b w816236 w418712 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.w212115 * K⌋₊ : ℝ) ≤ c ^ 3 * G.w212115 * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 w612669) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.w212115 * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.w212115 * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul w643909 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.w212115 * K * (G.u : ℝ) := by ring
    _ ≤ (G.w990750 i : ℝ) := hKu
    _ = 1 * (G.w990750 i : ℝ) := by ring
private theorem w757568 (w829812 : w131897 → w778835 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'))
    (w666257 : w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) : ∃ γ : w328301,
    (∀ k < G.n, w205776 γ (G.X k) = fun ω => w909024 b (G.w990750 k) (G.small (fun _ => 0) k ω)) ∧
      ∀ k < G.n, v780494 (fun ω => w136914 b (w205776 γ (fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (w829812 ω))) ω) ≠
        G.small (fun ω => w136914 b (w829812 ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.w924757 ≃ G.w924757 := Equiv.ofBijective G.w382898 G.w952255.bijective_of_finite
  have hU : w369767 fun ω => e (G.w317342 ω) := w063112.w523873 G.w405995 e
  obtain ⟨γ, hγ⟩ := conj' G.w405995.1 hU.1 (w063112.w664926 G.w405995 hU)
  have hc : ∀ ω, G.w317342 (γ.1.symm ω) = G.w382898 (G.w317342 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, w205776 γ (G.X k) = fun ω => w909024 b (G.w990750 k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.w924757 => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = w909024 b (G.w990750 k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change w909024 b (G.w990750 k) (G.w606036 0 (G.w299406 (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.w440504]
    exact G.w085597 0 (by omega) (fun m _ w304552 => by simp [w299406, w304552])
  have hR : w205776 γ G.R = G.R := funext fun ω => congrArg (fun t : G.w924757 => t.2.2.1) (hc ω)
  have hcop : ∀ j < G.N, w205776 γ (G.w007812 j) = G.w007812 j ∧ w205776 γ (G.w065886 j) = G.w065886 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.w924757 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.w924757 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  have w384938 : w205776 γ w829812 = w829812 := by
    rcases w666257 with rfl | ⟨j, hj, rfl⟩
    · exact hR
    · exact (hcop j hj).1
  refine ⟨γ, hX, ?_⟩
  intro k hk
  have w926297 : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = w136914 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => w136914 b (w829812 ω)) i ω =
        w136914 b (G.X i ω) + G.π i * G.small (fun ω => w136914 b (w829812 ω)) (i + 1) ω) →
      w136914 b (w205776 γ (fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (w829812 ω))) ω) =
        G.small (fun ω => w136914 b (w829812 ω)) k ω := by
    intro ω hno
    have h1 := G.w154975 (fun ω => w136914 b (w829812 ω)) ω (G.n - k) k rfl hk.le hno
    have w123109 : G.X k (γ.1.symm ω) = w909024 b (G.w990750 k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have w974540 : w829812 (γ.1.symm ω) = w829812 ω := congrFun w384938 ω
    change w136914 b (w251105 b (G.X k (γ.1.symm ω)) (G.v911147 k * w136914 b (w829812 (γ.1.symm ω)))) = _
    rw [w123109, w974540, w251105, ← w575385, h1, G.w886730 _ hk ω, w147857]
  have hw0 : ∀ i < G.n, v780494 (fun ω => G.small (fun _ => 0) i ω ≠
      w136914 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.w405657 (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun ω => by
        show w154501 b 0 < G.w005243
        rw [show w154501 b (0 : 𝓞 L) = 0 by simp [w154501]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have w540103 : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.w007812 j ω = G.w007812 j ω') →
      w136914 b (w829812 ω) = w136914 b (w829812 ω') := by
    intro ω ω' h hC
    rcases w666257 with rfl | ⟨j, hj, rfl⟩
    · rw [h]
    · rw [hC j hj]
  have w447218 : ∀ i < G.n, v780494 (fun ω => G.small (fun ω => w136914 b (w829812 ω)) i ω ≠
      w136914 b (G.X i ω) + G.π i * G.small (fun ω => w136914 b (w829812 ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.w405657 (fun ω => w136914 b (w829812 ω))
      w540103
      (fun ω => w861661 b (w829812 ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc v780494 (fun ω => w136914 b (w205776 γ (fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (w829812 ω))) ω) ≠
        G.small (fun ω => w136914 b (w829812 ω)) k ω)
      ≤ v780494 (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ w136914 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => w136914 b (w829812 ω)) i ω ≠
            w136914 b (G.X i ω) + G.π i * G.small (fun ω => w136914 b (w829812 ω)) (i + 1) ω)) := by
        apply w851837
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (w926297 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, v780494 (fun ω =>
          G.small (fun _ => 0) i ω ≠ w136914 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => w136914 b (w829812 ω)) i ω ≠
            w136914 b (G.X i ω) + G.π i * G.small (fun ω => w136914 b (w829812 ω)) (i + 1) ω) :=
        w483463 _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (w540753 _ _).trans (add_le_add (hw0 i hi') (w447218 i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end w865716
end w883580.Field

open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w970430 (w : w178017 L) (G : w865716 (w.v072991 1) w.w809109) (w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)))
    (w666257 : w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) : ∃ γ₀ : w328301,
    (∀ k < G.n, w205776 γ₀ (G.X k) = fun o => w909024 (w.v072991 1) (G.w990750 k) (G.small (fun _ => 0) k o)) ∧
    ∀ k < G.n, v780494 (fun o => w.w623945 1 (w205776 γ₀ (w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 w829812 o)) o ≠
      G.small (w.w623945 1 w829812) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
  obtain ⟨γ, hX, hpr⟩ := G.w757568 w829812 w666257
  haveI : Nonempty w.D := (w.v072991 1).index_nonempty
  have hD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  refine ⟨γ, hX, fun k hk => (hpr k hk).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hu.le
  have h2n : (0 : ℝ) ≤ 2 * (G.n : ℝ) := by positivity
  exact le_mul_of_one_le_right h2n hD

end w920300.v705012.w552089
