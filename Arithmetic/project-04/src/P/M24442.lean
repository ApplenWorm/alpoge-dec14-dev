import P.M16746
import P.M22744
import P.M36474
set_option autoImplicit false

noncomputable section
namespace w258468.w198629.Y
open MvPolynomial IntermediateField w848704 Set w803620.w975758
open w803620.v893965 (v468098 v566686)
open w258468.W (w199358 w488775 w235323)

theorem v879284 {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, w803620.v893965.w685947 e X) → w258468.v820467 c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (w519884 : v468098 δ Z) (dom : ∃ e, w803620.v893965.w685947 e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ v566686 (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, w512847⟩ := w519884
  obtain ⟨w719710, w976298⟩ : ∃ w719710 : Set (MvPolynomial (Fin N) k), w719710 = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ v566686 (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ w719710, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ w719710, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [w512847]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := v989340 (Ω := adjoin ℚ t) A
      have w734432 : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ w719710 := fun i => by
        rw [w976298]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (w512847 ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (w268712 li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (w734432 i), mul_zero]
    obtain ⟨P, p1, p2, w042049⟩ := H Z ⟨w719710, fun A hA => (w976298 ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, w042049⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [w976298] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def w732326 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (w732326 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + w732326 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem w545244 {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), v468098 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 (c₁ δ) Z)
    (w317477 : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), v468098 δ Z → (∃ e, w803620.v893965.w685947 e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ v566686 Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), v468098 δ X → (∀ Z, w508020 X Z → (N : ℕ∞) < (w861963 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ w732326 c₁ c₂ n δ ∧ v566686 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 (w732326 c₁ c₂ n δ) Z ∧ ∀ e, ¬ w803620.v893965.w685947 e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z w512847 => ((h Z (h3 Z w512847).1).not_ge ?_).elim⟩
    simpa using w203500 (h3 Z w512847).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = w732326 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : w732326 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, w617143, w020316, w209388⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ v566686 Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, w508020 X Y ∧ v468098 (B₁ + B₃) Y ∧ ∀ e, ¬ w803620.v893965.w685947 e Y := fun Z w512847 => by
      obtain ⟨iZ, w519884⟩ := w209388 Z w512847
      by_cases q : ∃ e, w803620.v893965.w685947 e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, w042049⟩ := w317477 B₁ n₁ Z (w281881 l₁ w519884) q
        rw [← e₂] at p1
        obtain ⟨𝒴, w223984, y2, w501625⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := w519884
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := w224796 iZ
            have := w224796 iY
            have lt : w861963 Z < w861963 Y := ⟨fun A hA => w102101.2 fun y hy => w102101.1 hA y (w403479 iY hy).1,
              fun le => p2 (w102101.1 (le (w102101.2 fun y hy => (w403479 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at w223984 w501625
        refine ⟨𝒴, w223984.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, w042049 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, w234395, w370372⟩ := w501625 Y hY
        refine ⟨⟨?_, iY.2⟩, w281881 (Nat.le_add_left _ _) w234395, w370372⟩
        obtain ⟨T, -, hT⟩ := w234395
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨w403479 iZ (w403479 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, w281881 (l₁.trans (Nat.le_add_right _ _)) w519884, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 w207706 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (w501896 (finite_of_encard_le_coe w617143) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (w617143.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, w512847, w526532⟩ := w020316.ge hx.1
      obtain ⟨Y, hY, w848998⟩ := f2 Z w512847 ⟨w526532, hx.2⟩
      exact ⟨Y, mem_biUnion w512847 hY, w848998⟩
    · obtain ⟨Z, w512847, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, w234395, q⟩ := w207706 Z w512847 Y hY
      exact ⟨iY, w281881 (Nat.le_add_left _ _) w234395, q⟩

theorem w841360 {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ w199358 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ w199358 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, w732326 c₁ c₂ n δ ≤ w199358 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (w235323 (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = w732326 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : w732326 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : w488775 20 1000000 δ B₁ := e₁ ▸ w488775.max (w488775.v570375 le_rfl) ((b₁ δ).trans (w235323 (by norm_num) (by norm_num) le_rfl))
    have h2 : w488775 20 1000100 δ (c₂ B₁) := w488775.mono (w488775.v987712 (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : w488775 20 1000100 δ B₂ := e₂ ▸ w488775.max (w488775.mono h1 (by norm_num)) h2
    have h4 : w488775 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ w488775.v987712 (ih B₂) h3 le_rfl
    have h5 : w488775 20 (1000200 * (n + 1) + 1000100) δ B₁ := w488775.mono h1 (by omega)
    rw [eB]
    exact w488775.mono (w488775.add (w488775.mul (w488775.mono h5 (Nat.le_succ _)) (w488775.v639272 h4 (by norm_num) (by norm_num)) (by norm_num)) (w488775.mono (w488775.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem w511153 (w856426 : w258468.Y.w182884) (w924562 : w258468.Y.w472418) : w258468.Y.w696546 := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := w856426 v w
  obtain ⟨c₁, b₁, h₁⟩ := w924562
  refine ⟨fun s => w732326 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X w766565 => ?_⟩
  · have n1 : w488775 21 1 s 250 := w488775.v952775 (j := 0) (by norm_num) (by norm_num)
    have w570428 : w488775 21 2 s (250 * 250) := w488775.mul n1 n1 (by norm_num)
    have w074350 : w488775 21 3 s (250 * 250 * 250) := w488775.mul w570428 (w488775.mono n1 (by norm_num)) (by norm_num)
    have s2 : w488775 21 3 s (s + 1 + 1) := w488775.mono (w488775.v639272 (w488775.v639272 (w488775.v570375 (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : w488775 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (w488775.mul w074350 s2 (by norm_num))
    exact w488775.mono (w488775.v480059 (w841360 b₁ b₂ (s + 1) s) (w488775.v570375 le_rfl) hb (by norm_num)) (by norm_num)
  · exact w545244 (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => v879284 t (h₂ δ k N hδ t ht)) (s + 1) s hN X w766565
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end w258468.w198629.Y
