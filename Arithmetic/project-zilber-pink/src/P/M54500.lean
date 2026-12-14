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

theorem w693421 (x : w048932 (P ⊕ Z)) : v463997 F w σ (w156992 (push x.y x.T) id) = v463997 F w σ x := by
  simp only [v463997, v412880.push']; rfl

theorem w410231 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    v463997 F w σ (w156992 (w595371 S T) id) = v463997 F w σ (w156992 S id) + v463997 F w σ (w156992 T id) := by
  simp only [v463997, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [v412880.mul _ S T id hS hT]

theorem w812619 : v463997 F w σ (w156992 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = w472680 (A := Unit) univ :=
    funext fun z => by simp [w472680]
  simp [v463997, this, v412880.v791575]

theorem w686301 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (w156992 (v921748.w391106 f W) id) ≤ F.val (w156992 W (Sum.elim id s)) :=
  (F.w493881 (Sum.elim id s) _ (v921748.w384715 Z (v921748.w391106 f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [v921748.w384715]) id).trans (F.v163401 (w578851 f W) _)

def w735334 (w : Ω → ℝ) (G : ℝ) : Set (w552359.w662671 ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (v463997 F w σ (w156992 b.1.f id) / G) ≤ b.2)}

theorem w372958 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    v798222 (F.w198251 id G) (w735334 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (v463997 F w σ (w156992 (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [w812619, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change w552359.w595371 a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [w552359.w595371, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [w552359.w595371, e])
    change Real.exp (v463997 F w σ (w156992 (w595371 a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [w410231 F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold v412880.w198251
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [v921748.w391106, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (w156992 (v921748.w391106 f b.1.f) id) = ∑ ω, w ω * F.val (w156992 (v921748.w391106 f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ v463997 F w σ (w156992 b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (w686301 F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem w042598 {G : ℝ} (hG : 0 < G) (x : w048932 P) :
    G * Real.log (F.w198251 id G (w552359.w482155 (push x.y x.T))) = F.val x := by
  have e : F.val (w156992 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold v412880.w198251
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem w298382 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.v881741 (id : P → P)]⟩
  obtain ⟨φ, h', hb, w524954⟩ := (w372958 F σ hw hw1 hs).w818397 (F.w017687 id hg hs)
  obtain ⟨H, hH⟩ := v412880.w121296 h'
  refine ⟨H.v563462 s hs.le, v412880.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (w524954 (w552359.w482155 (push x.y x.T)))).trans
      (w042598 F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact w025324 F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w081962 hT x.y)
  have h1 := h'.v207317 _ t ht
  have := hb (w552359.w482155 (push x.y x.T), Real.exp (v463997 F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (w693421 F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure w727695 (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, v412880 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : v412880 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.v663963 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : v412880 P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : v412880 (P ⊕ Z), 𝒞 G ∧ G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x

theorem w727695.v804236 [Nonempty P] {𝒞 : ∀ {Q : Type}, v412880 Q → Prop} (h𝒞 : w727695 w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : v412880 (P ⊕ Z), 𝒞 G ∧
      (∀ x : w048932 P, (∀ v, .inl (x.y v) ∈ s) → (G.v663963 Sum.inl).val x = F.val x) ∧
      ∀ x : w048932 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ v463997 F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.v663963 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.v663963 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : v412880 _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem w131329 {Q : Type} (x : w048932 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem w727695.v006164 [Nonempty P] {𝒞 : ∀ {Q : Type}, v412880 Q → Prop} (h𝒞 : w727695 w 𝒞)
    (hmem : 𝒞 F) : ∃ G : v412880 (P ⊕ Z), (∀ O, (∀ H : v412880 (P ⊕ Z), 𝒞 H → H.v974137 O) → G.v974137 O) ∧
      G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x := by
  choose w413139 hC hA hB using h𝒞.v804236 F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have w000881 : ∀ x : w048932 (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (w131329 x)
  obtain ⟨G, hG, hMod⟩ := v412880.w326539 𝒰 w413139 fun p q =>
    ⟨_, (w000881 (w156992 (w472680 (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), v412880.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((w000881 x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((w000881 {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem w823287 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x :=
  let ⟨G, _, h⟩ := w727695.v006164 (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (w298382 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem w162646 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : v412880 (P ⊕ Z),
    (∀ O, F.v974137 O → G.v974137 O) ∧ G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x := by
  obtain ⟨w644953, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.v663963 f).val x = (F.v663963 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.v663963 (Sum.elim id (σ w644953)), fun O h => h.v663963 _,
    v412880.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [v463997, ← one_mul ((F.v663963 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem w132032 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : v412880 (P ⊕ Z), G.v663963 Sum.inl = F ∧ ∀ x, G.val x ≤ v463997 F w σ x :=
  (w162646 F σ hw1).imp fun _ h => h.2

end w357961.v651840
