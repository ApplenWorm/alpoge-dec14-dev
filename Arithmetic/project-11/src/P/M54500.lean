module

public import P.M00506
public import P.M60759

@[expose] public section

open Finset Filter Topology

namespace w357961.v651840

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def v463997 (F : v412880 P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : w048932 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x

variable (F : v412880 P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem w025324 (hw : ∀ ω, 0 ≤ w ω) (x : w048932 (P ⊕ Z)) : 0 ≤ v463997 F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (v412880.v479103 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem w693421 (x : w048932 (P ⊕ Z)) : v463997 F w σ (w156992 (push x.y x.T) id) = v463997 F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.v663963 (Sum.elim id (σ ω))).push' x.y x.T id)

theorem w410231 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    v463997 F w σ (w156992 (w595371 S T) id) = v463997 F w σ (w156992 S id) + v463997 F w σ (w156992 T id) := by
  simp only [v463997, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (v412880.mul _ S T id hS hT)

theorem w812619 : v463997 F w σ (w156992 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.v663963 (Sum.elim id (σ ω))).v791575 (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : w472680 (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [w472680]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem w686301 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (w156992 (v921748.w391106 f W) id) ≤ F.val (w156992 W (Sum.elim id s)) := by
  refine le_trans ?_ (F.v163401 (S := v921748.w384715 Z (v921748.w391106 f W)) (w578851 f W) (Sum.elim id s))
  exact F.w493881 (Sum.elim id s) (v921748.w391106 f W) (v921748.w384715 Z (v921748.w391106 f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem w620160 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (w156992 (v921748.w391106 f W) id) ≤ v463997 F w σ (w156992 W id) :=
  calc F.val (w156992 (v921748.w391106 f W) id) = ∑ ω, w ω * F.val (w156992 (v921748.w391106 f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (w686301 F f W (σ                               ω)) (hw ω)

def w735334 (w : Ω → ℝ) (G : ℝ) : Set (w552359.w662671 ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (v463997 F w σ (w156992 b.1.f id) / G) ≤ b.2)}

theorem w372958 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    v798222 (F.w198251 id G) (w735334 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (v463997 F w σ (w156992 (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [w812619, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (v463997 F w σ (w156992 (w595371 b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [w410231 F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold v412880.w198251
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [v921748.w391106, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (w620160 F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem w042598 {G : ℝ} (hG : 0 < G) (x : w048932 P) :
    G * Real.log (F.w198251 id G (w552359.w482155 (push x.y x.T))) = F.val x := by
  have hx : F.val (w156992 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold v412880.w198251
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem w298382 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.v881741 (id : P → P)]
  obtain ⟨φ, hφ, hu, w524954⟩ := (w372958 F σ hw hw1 hs).w818397 (F.w017687 id (by linarith) hs)
  obtain ⟨G, hG⟩ := v412880.w121296 hφ
  refine ⟨G.v563462 _ hs.le, v412880.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← w042598 F hs x, ← w524954]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (w156992 T x.y)) hT).trans (G.zero _)
      rw [v412880.w068595, this, mul_zero]
      exact w025324 F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (w081962 hT x.y)
      have hle := hu (w552359.w482155 (push x.y x.T), Real.exp (v463997 F w σ (w156992 (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [v412880.w068595, hG, ← le_div_iff₀' hs, ← w693421,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.v207317 _ t ht))]
      exact hle

end finite

structure w727695 (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, v412880 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : v412880 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.v663963 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : v412880 P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : v412880 (P ⊕ Z), 𝒞 G ∧ G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x

theorem w727695.v804236 [Nonempty P] {𝒞 : ∀ {Q : Type}, v412880 Q → Prop} (h𝒞 : w727695 w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : v412880 (P ⊕ Z), 𝒞 G ∧
      (∀ x : w048932 P, (∀ v, .inl (x.y v) ∈ s) → (G.v663963 Sum.inl).val x = F.val x) ∧
      ∀ x : w048932 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ v463997 F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.v663963 ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.v663963 τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.v663963 τ).v663963 Sum.inl).val x = (G.v663963 Sum.inl).val (w156992 x.T (ρ ∘ x.y)) := rfl
      _ = F.val (w156992 x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (w156992 x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have w573381 := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at w573381
      · exact hρ p w573381
      · simp [ι, τ, w573381]
    exact congrArg (fun y => w ω * F.val (w156992 x.T y)) e

theorem w131329 {Q : Type} (x : w048932 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem w727695.v006164 [Nonempty P] {𝒞 : ∀ {Q : Type}, v412880 Q → Prop} (h𝒞 : w727695 w 𝒞) (hmem : 𝒞 F) :
    ∃ G : v412880 (P ⊕ Z), (∀ O, (∀ H : v412880 (P ⊕ Z), 𝒞 H → H.v974137 O) → G.v974137 O) ∧ G.v663963 Sum.inl = F ∧
      ∀ x, G.val x ≤ v463997 F w σ x := by
  classical
  choose H hH hF hle using h𝒞.v804236 F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have w000881 : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ v463997 F w σ x := fun x =>
    ((w131329 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, w245098⟩ := v412880.w326539 𝒰 H fun p q => ⟨_, (w000881 _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => w245098 O (.of_forall fun s => h _ (hH s)), v412880.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (w000881 x)⟩
  refine tendsto_nhds_unique (hG (w156992 x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((w131329 (w156992 x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem w823287 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x :=
  have all : w727695 w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (w298382 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.v006164 F σ trivial).imp fun _ h => h.2

theorem w162646 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : v412880 (P ⊕ Z), (∀ O, F.v974137 O → G.v974137 O) ∧
    G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x := by
  rcases isEmpty_or_nonempty Ω with w976298 | ⟨⟨w644953⟩⟩
  · simp at hw1
  refine ⟨F.v663963 (Sum.elim id (σ w644953)), fun O h => v412880.v974137.v663963 h _, v412880.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (v412880.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (w156992 x.T y)) (Subsingleton.elim ..)

theorem w132032 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x :=
  (w162646 F σ hw1).imp fun _ h => h.2

end w357961.v651840
