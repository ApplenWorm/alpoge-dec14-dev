module

public import P.M44762
public import P.M80661
import P.M01645
import P.M90789
import P.M58996
import P.M10674
import P.M03765
import P.M19347
import P.M94857
import P.M82133
import P.M94378
import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.w296500
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

section Geometry
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

private theorem w462056 (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := w933315 x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem w528908 {𝒦 : Set X} (w209780 : w062227 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : w225675 f = w225675 f') (hef : w530770 e f = w530770 e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : w530770 (e ⊞₂ g) (f' ⊞₂ g) = w530770 e f' + w530770 e g + w530770 f' g + w530770 g g := by
    rw [w209780.add _ hf' _ hg _ (w209780.box _ he _ hg), w044525 _ f', w044525 _ g, w209780.add _ he _ hg _ hf',
      w209780.add _ he _ hg _ hg, w044525 f' e, w044525 f' g, w044525 g e]
    ring
  have a2 : w530770 e (f' ⊞₂ g) = w530770 e f' + w530770 e g := w209780.add _ hf' _ hg _ he
  have w098289 : w530770 f g = w530770 f' g := by
    have h1 := w909958 f g
    rw [hfg, w909958, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := v758105 (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := v758105 e f
    rw [w909958, w909958, a1, ← w206583 g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := w649846 (w462056 g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : w281695 e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← w275544]; rfl
    have w066881 : w281695 (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← w275544]; rfl
    rw [m1, w066881, hfg] at hm
    exact hm
  have hq : w530770 (e ⊞₂ f) g = w530770 e g + w530770 f g := by
    have h1 := congrArg (fun x => w225675 x ^ 2) hm'
    simp only [w909958, w889675, w126598, mul_pow] at h1
    rw [a1, w206583 g] at h1
    have hn2 : w225675 f ^ 2 = w225675 f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [w098289]
    linarith
  refine w966426 ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 ?_)
    rw [w909958, w909958, w909958, w909958, a2, hq, hn, hef, w098289]
    ring
  · have w747348 : w530770 e (e ⊞₂ f) + w530770 e g ≤ w530770 (e ⊞₂ f ⊞₂ g) e := by
      rw [w044525 _ e]; exact w828581 e _ g
    have w583709 : w530770 (f' ⊞₂ g) (e ⊞₂ f) + w530770 (f' ⊞₂ g) g ≤ w530770 (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [w044525 _ (f' ⊞₂ g)]; exact w828581 _ _ g
    have w462446 : w530770 (e ⊞₂ f) f + w530770 (e ⊞₂ f) g ≤ w530770 (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, w044525 (f ⊞₂ g)]; exact w828581 _ f g
    have c1 : w530770 e (e ⊞₂ f) = w225675 e ^ 2 + w530770 e f := w539883.w319931 e f
    have c2 : w530770 (e ⊞₂ f) f = w225675 f ^ 2 + w530770 f e := by
      rw [w044525, w661912]; exact w539883.w319931 f e
    have w915672 : w530770 (f' ⊞₂ g) g = w225675 g ^ 2 + w530770 g f := by
      rw [← hfg, w044525, w661912]; exact w539883.w319931 g f
    rw [w909958, w909958, a2]
    rw [hq] at w462446
    have hn2 : w225675 f ^ 2 = w225675 f' ^ 2 := by rw [hn]
    have w674330 := w044525 f e
    have w399631 := w044525 g f
    linarith

end Geometry

section w263960

private theorem w008136 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : w883580.w849085 n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem w531920 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : w883580.w849085 n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem w624362 (w974735 : b - c ≤ a - c) (w127870 : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at w127870; exact (le_min_iff.1 w127870).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 w974735
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at w974735; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 w974735)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at w127870; exact w127870
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end w263960

section Cones
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w300356 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : w131897 → Γ₀} (hX : w369767 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : w131897 → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : w369767 Y := by
  have w179044 : Y = f ∘ X := funext hY
  rw [w179044]
  exact hX.comp (w904530 f hf)

private theorem w645198 {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) (α : σ) :
    w369767 (v908891 (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem w279026 {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) :
    w369767 fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (w546029 (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem w812984 {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) : w369767 X :=
  w300356 h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem w740561 {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), w883580.w849085 n a → w883580.w255659 S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), w883580.w849085 n a → w883580.w255659 S n a (fun ω => Y ω α) ∈ ℒ) ∧
      w851296 W X ∈ ℒ ∧ w851296 W Y ∈ ℒ := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun x ω => Sum.elim (X ω) (Y ω) x) (w279026 h)
  have hX : w369767 X := w812984 h
  have hY : w369767 Y := w300356 h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, w900957, fun α a ha => hmem (Sum.inl α) _ (w883580.Cone.w616143 S ha),
    fun α a ha => hmem (Sum.inr α) _ (w883580.Cone.w616143 S ha), ?_, ?_⟩
  · rw [w845605 (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact w900957.w298875 fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [w845605 (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact w900957.w298875 fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem w558921 {ℒ : Set W.M.F} (w900957 : w062227 ℒ) {X : w131897 → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), w883580.w849085 n a → w883580.w255659 S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α)) : w883580.Cone.v896483 S n a X ∈ ℒ :=
  w900957.w298875 fun α _ => hm α _ (ha α)

private theorem w170949 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α))
    (hb : ∀ α, w883580.w849085 n (b α)) (hab : ∀ α m, ∀ μ ∈ v383305 p, a α m μ ≤ b α m μ)
    {X Y Z : w131897 → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (w512847 : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : w369767 (v908891 X Y)) (w655231 : w369767 (v908891 Z Y)) :
    w883580.Cone.v896483 S n a Z ⊞₂ w883580.Cone.v896483 S n b Y = w883580.Cone.v896483 S n a X ⊞₂ w883580.Cone.v896483 S n b Y := by
  obtain ⟨ℒ, w900957, hX, hY, -⟩ := w740561 S hXY
  obtain ⟨ℒ', w312156, hZ', hY', -⟩ := w740561 S w655231
  simp only [w883580.Cone.v896483]
  rw [← w312156.w761187 (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← w900957.w761187 (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine w660159 fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ v383305 p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := w883580.Cone.w356145 S (ha α) (hb α) 0 hle β χ (w645198 hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [w512847]
  rw [hz]
  exact key

private theorem w172227 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α))
    (hb : ∀ α, w883580.w849085 n (b α)) {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) :
    w883580.Cone.v896483 S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      w883580.Cone.v896483 S n a X ⊞₂ w883580.Cone.v896483 S n b Y :=
  w883580.Cone.w333059 S (by rintro (α | α); exacts [ha α, hb α]) (w279026 h)

private theorem w521873 {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α))
    (hb : ∀ α, w883580.w849085 n (b α)) (ha' : ∀ α, w883580.w849085 n (a' α)) (hb' : ∀ α, w883580.w849085 n (b' α))
    {X Y : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 X Y)) :
    w530770 (w883580.Cone.v896483 S n a X ⊞₂ w883580.Cone.v896483 S n b Y) (w883580.Cone.v896483 S n a' X ⊞₂ w883580.Cone.v896483 S n b' Y) =
      ∑ α, w883580.Cone.v376252 p n (a α) (a' α) + ∑ α, w883580.Cone.v376252 p n (b α) (b' α) := by
  have hs : ∀ x, w883580.w849085 n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, w883580.w849085 n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← w172227 S ha hb h, ← w172227 S ha' hb' h,
    w883580.Cone.w241033 S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (w279026 h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem w797841 {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ v383305 p, a α m μ = b α m μ)
    (X : w131897 → σ → ZMod (p ^ n)) : w883580.Cone.v896483 S n a X = w883580.Cone.v896483 S n b X := by
  unfold w883580.Cone.v896483 w883580.w255659
  refine w660159 fun α _ => w660159 fun m _ => ?_
  congr 1
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem w766767 {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ v383305 p, a i μ * b i μ = a i μ * b' i μ) :
    w883580.Cone.v376252 p n a b = w883580.Cone.v376252 p n a b' := by
  unfold w883580.Cone.v376252
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold w025060
  congr 1
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w287180 (hW : w883580.w356041) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, w883580.w849085 n (ξ₁ α))
    (h₂ : ∀ α, w883580.w849085 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ v383305 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ v383305 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (w974735 : ∀ α i, ∀ μ ∈ v383305 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (w127870 : ∀ α i, ∀ μ ∈ v383305 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : w131897 → σ → ZMod (p ^ n)} (w546225 : w369767 (v908891 A Δ)) :
    (w883580.Cone.v896483 S n ξ₁ A ⊞₂ w883580.Cone.v896483 S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • w851296 W Δ =
      w883580.Cone.v896483 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (w883580.Cone.v896483 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • w851296 W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have w238075 : ∀ α, w883580.w849085 n (e₁ α) := by rw [he₁]; exact fun α => w008136 (h₁ α) (hc α)
  have w177267 : ∀ α, w883580.w849085 n (f₁ α) := by rw [hf₁]; exact fun α => w531920 (h₁ α) (hc α)
  have w427993 : ∀ α, w883580.w849085 n (e₂ α) := by rw [he₂]; exact fun α => w008136 (h₂ α) (hc α)
  have w099837 : ∀ α, w883580.w849085 n (f₂ α) := by rw [hf₂]; exact fun α => w531920 (h₂ α) (hc α)
  set B : w131897 → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let w504417 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let w284857 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have w981318 : w369767 (v908891 A B) := w300356 w546225 (w504417.prod (w504417 - w284857))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [w504417, w284857]⟩) fun ω => by simp [v908891, w504417, w284857, hB]
  have w758919 : w369767 (v908891 B A) := w300356 w546225 ((w504417 - w284857).prod w504417)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [w504417, w284857]⟩) fun ω => by simp [v908891, w504417, w284857, hB]
  have w428454 : w369767 (v908891 Δ A) := w300356 w546225 (w284857.prod w504417)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [w504417, w284857]⟩) fun ω => by simp [v908891, w504417, w284857]
  have w450755 : w369767 (v908891 Δ B) := w300356 w546225 (w284857.prod (w504417 - w284857))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [w504417, w284857]⟩) fun ω => by simp [v908891, w504417, w284857, hB]
  have w173327 : w369767 (v908891 B Δ) := w300356 w546225 ((w504417 - w284857).prod w284857)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [w504417, w284857]⟩) fun ω => by simp [v908891, w504417, w284857, hB]
  have w871664 : w369767 A := w812984 w546225
  have w918499 : w369767 B := w812984 w758919
  have uD : w369767 Δ := w812984 w428454
  obtain ⟨w586009, w247543, w483020, w775298, -, -⟩ := w740561 S w981318
  obtain ⟨w022093, w474562, w935642, w043686, -, w840878⟩ := w740561 S w546225
  obtain ⟨w317303, w230869, w276144, w918874, w777980, -⟩ := w740561 S w450755
  have hG₂ : K • w851296 W Δ ∈ w022093 := w474562.smul K _ w840878
  have w579846 : K • w851296 W Δ ∈ w317303 := w230869.smul K _ w777980
  have w665027 : w883580.Cone.v896483 S n ξ₁ A = w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n f₁ A := by
    rw [← w883580.Cone.w422331 S w238075 w177267 w871664]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have w865909 : w883580.Cone.v896483 S n ξ₂ B = w883580.Cone.v896483 S n e₂ B ⊞₂ w883580.Cone.v896483 S n f₂ B := by
    rw [← w883580.Cone.w422331 S w427993 w099837 w918499]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : w883580.Cone.v896483 S n ξ₁ A ⊞₂ w883580.Cone.v896483 S n ξ₂ B =
      (w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ B) ⊞₂
        (w883580.Cone.v896483 S n f₁ A ⊞₂ w883580.Cone.v896483 S n f₂ B) := by
    rw [w665027, w865909]
    exact w247543.w593003 (w558921 S w247543 w483020 w238075) (w558921 S w247543 w483020 w177267) (w558921 S w247543 w775298 w427993)
      (w558921 S w247543 w775298 w099837)
  have w944894 : w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ B =
      w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ Δ := by
    have h := w170949 S w427993 w238075 (fun α m μ hμ => by simp only [he₁, he₂]; exact w974735 α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      w758919 w428454
    rw [w661912, ← h, w661912]
  have w296595 : w883580.Cone.v896483 S n f₁ A ⊞₂ w883580.Cone.v896483 S n f₂ B =
      w883580.Cone.v896483 S n f₁ Δ ⊞₂ w883580.Cone.v896483 S n f₂ B :=
    (w170949 S w177267 w099837 (fun α m μ hμ => by simp only [hf₁, hf₂]; exact w127870 α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) w981318 w450755).symm
  have hff : (w883580.Cone.v896483 S n f₁ Δ ⊞₂ w883580.Cone.v896483 S n f₂ B) ⊞₂ K • w851296 W Δ =
      (w883580.Cone.v896483 S n f₂ A ⊞₂ w883580.Cone.v896483 S n f₁ Δ) ⊞₂ K • w851296 W Δ := by
    have hle := w883580.Cone.w717079 S w099837 (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ w173327
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [w230869.v084743 (w558921 S w230869 w276144 w177267) (w558921 S w230869 w918874 w099837) w579846, ← hle,
      ← w474562.v084743 (w558921 S w474562 w043686 w177267) (w558921 S w474562 w935642 w099837) hG₂,
      w661912 (w883580.Cone.v896483 S n f₁ Δ)]
  have hn : w225675 (w883580.Cone.v896483 S n f₁ Δ ⊞₂ w883580.Cone.v896483 S n f₂ B) =
      w225675 (w883580.Cone.v896483 S n f₂ A ⊞₂ w883580.Cone.v896483 S n f₁ Δ) := by
    have w674330 := w521873 S w177267 w099837 w177267 w099837 w450755
    have w399631 := w521873 S w099837 w177267 w099837 w177267 w546225
    rw [w206583] at w674330 w399631
    exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [w674330, w399631]; ring)
  have hef : w530770 (w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ Δ)
      (w883580.Cone.v896483 S n f₁ Δ ⊞₂ w883580.Cone.v896483 S n f₂ B) =
      w530770 (w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ Δ)
        (w883580.Cone.v896483 S n f₂ A ⊞₂ w883580.Cone.v896483 S n f₁ Δ) := by
    conv_lhs => rw [← w944894, ← w296595]
    rw [w521873 S w238075 w427993 w177267 w099837 w981318, w521873 S w238075 w427993 w099837 w177267 w546225]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => w766767 fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (w624362 (w974735 α i μ hμ) (w127870 α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (w624362 (w974735 α i μ hμ) (w127870 α i μ hμ)).2.2.2
  have he : w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n e₂ Δ ∈ w022093 :=
    w474562.box _ (w558921 S w474562 w935642 w238075) _ (w558921 S w474562 w043686 w427993)
  have hf' : w883580.Cone.v896483 S n f₂ A ⊞₂ w883580.Cone.v896483 S n f₁ Δ ∈ w022093 :=
    w474562.box _ (w558921 S w474562 w935642 w099837) _ (w558921 S w474562 w043686 w177267)
  have w359813 := w528908 w474562 he hf' hG₂ hff hn hef
  have hmax : w883580.Cone.v896483 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      w883580.Cone.v896483 S n e₁ A ⊞₂ w883580.Cone.v896483 S n f₂ A := by
    rw [← w883580.Cone.w422331 S w238075 w099837 w871664]
    refine w797841 S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (w624362 (w974735 α m μ hμ) (w127870 α m μ hμ)).1
  have w159613 : w883580.Cone.v896483 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      w883580.Cone.v896483 S n e₂ Δ ⊞₂ w883580.Cone.v896483 S n f₁ Δ := by
    rw [← w883580.Cone.w422331 S w427993 w177267 uD]
    refine w797841 S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (w624362 (w974735 α m μ hμ) (w127870 α m μ hμ)).2.1
  rw [hq, w944894, w296595, w359813, hmax, w159613, ← w474562.v084743 he hf' hG₂,
    ← w474562.v084743 (w474562.box _ (w558921 S w474562 w935642 w238075) _ (w558921 S w474562 w935642 w099837))
      (w474562.box _ (w558921 S w474562 w043686 w427993) _ (w558921 S w474562 w043686 w177267)) hG₂,
    w474562.w593003 (w558921 S w474562 w935642 w238075) (w558921 S w474562 w043686 w427993) (w558921 S w474562 w935642 w099837)
      (w558921 S w474562 w043686 w177267)]

end w920300.v795985.w296500
