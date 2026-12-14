module

public import P.M03255
import P.M23617
import P.M32961
import P.M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem w873096 {s R G : ℝ} (hG : 0 < G) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ)
    (b' : κ' → v879065 B) (a' : ι' → v879065 B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).w570589 ≤ R) (ha : ∀ i, (a i).w570589 ≤ R)
    (hb' : ∀ k, (b' k).w570589 ≤ R) (ha' : ∀ i, (a' i).w570589 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (w482381 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (w482381 s b a m).ex F G * (w482381 s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := v879065.w920438 (A := A)
  have n' := v879065.w920438 (A := B)
  refine ⟨w356819.w373229 F b a m b' a' m' hG, ?_⟩
  refine (w356819.w572283 F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (w930260.w068577 ..) (w930260.w068577 ..)
  · linarith

theorem w462091 (s G : ℝ) (t u : v879065 A) (t' u' : v879065 B) :
    (v908891 s (t.mul t') (u.mul u')).ex F G = (v908891 s t u).ex F G * (v908891 s t' u').ex F G :=
  w356819.w462091 F s G t u t' u'
theorem w875455 (s G c d : ℝ) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ) :
    (w482381 s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (w482381 s b a m).ex F G := by
  rw [w290683, add_comm]
theorem w353526 {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, v879065 (A p)) :
    (v908891 s (v879065.v361912 t) (v879065.v361912 u)).ex F G = ∏ p, (v908891 s (t p) (u p)).ex F G :=
  w356819.w353526 F s G t u
theorem w425390 {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : v879065 A) (a : ι → v879065 A) :
    (w482381 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (w482381 s (fun _ : Unit => v879065.v361912 fun _ : P => t) (fun f : P → ι => v879065.v361912 fun p => a (f p))
        fun _ _ => 1).ex F G :=
  w356819.w425390 F hG t a
theorem w104303 (s s' : ℝ) (t u : v879065 A) : (v908891 (s + s') t u).w671985
    ((v908891 s (v879065.v425603 A) u).mul ((v908891 s' t (v879065.v425603 A)).shift !₂[0, s])) :=
  w356819.w104303 s s' t u

theorem w485205 (s : ℝ) (τ u : v879065 A) : (v908891 s τ u).w671985 ((v908891 s (v879065.v425603 A) u).mul
    ((v908891 0 τ (v879065.v425603 A)).shift !₂[0, s])) := by
  simpa using w104303 s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)}
  {u' : C' → ∀ σ, v879065 (ℬ σ)} {t' : R' → ∀ σ, v879065 (ℬ σ)}

theorem w180259.mul (hs : 0 < s) {r : w879198 C R} {r' : w879198 C' R'} {r₂ : w879198 (C × C') (R × R')}
    (h : w180259 F 𝒰 s u t r) (h' : w180259 F 𝒰 s u' t' r')
    (h₂ : w180259 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : w023300 𝒰 u) (ht : w023300 𝒰 t) (hu' : w023300 𝒰 u') (ht' : w023300 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, w802510, w610867⟩ := w081569.w755906 hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', w694965, w918091, w314589, w777367⟩ :=
    w081569.w755906 hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← w323304.w542204] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (w081569.w488905 (s := s) l
    (hρ.add w694965 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact w356819.w572283 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (w918091 σ))
      (fun k l => (w610867 σ k l).trans (le_add_of_nonneg_right (w918091 σ)))
      (fun i l => (w802510 σ i l).trans (le_add_of_nonneg_right (w918091 σ)))
      (fun k l => (w777367 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (w314589 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact w356819.w373229 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem w180259.w668494 (hs : 0 < s) {r : w879198 C R} (h : w180259 F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : w930260, Y.T ≠ 0 ∧ Y.w830936 F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).w671985 (w356819.w453731 (t t₀ σ) Y)) : r.w173425 τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := w081569.w488905 (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, w573381, hy, hi⟩
  refine (w356819.w757358 F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (w930260.w671985.w222813 F (w590455 (fun o => ?_) (fun _ => .v419109 _) m)
      hs) (by positivity))
  exact o.rec ((v879065.w671985.v419109 _).up (by linarith)) fun _ => .v419109 _

omit [𝒰.NeBot] in
private theorem w222225 {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (v879065.v425603 _).w671985 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).w464261 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : w930260, Y.T ≠ 0 ∧ Y.w830936 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).w570589) ∧ (t τ σ).w671985 (w356819.w453731 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, w573381, hy, hi⟩ :=
    w356819.w836453 F (t τ σ) (v879065.w806102 _) (v879065.w920438 _)
  exact ⟨Y, hT, w573381 ▸ h₂, hy, hi.trans (w356819.w427479 h₁ Y)⟩

theorem w180259.w821800 (hs : 0 < s) {r : w879198 C R} (h : w180259 F 𝒰 s u t r) (ht : w023300 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (v879065.v425603 _).w671985 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).w464261 F ≤ 0) : r.w173425 τ t₀ :=
  h.w668494 F hs (ht τ) (fun _ => v879065.w806102 _) (w222225 F h₀ hg)

theorem w180259.w495619 (hs : 0 < s) {w188269 : C → ∀ σ, v879065 (𝒜 σ × ℬ σ)} {r₂ : w879198 C (R × R')}
    (h : w180259 F 𝒰 s w188269 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : w023300 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (v879065.v425603 _).w671985 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).w464261 F ≤ 0)
    (k : R') : r₂.w173425 (τ, k) (t₀, k) :=
  h.w668494 F hs (ht τ) (fun _ => v879065.w806102 _) <| (w222225 F h₀ hg).mono
    fun _ ⟨Y, hT, w573381, hy, hi⟩ =>
      ⟨Y, hT, w573381, hy, (hi.mul (.v419109 _)).trans (w356819.w051399 _ _ _)⟩
theorem w180259.w815144 (hs : 0 < s) {w188269 : C → ∀ σ, v879065 (𝒜 σ × ℬ σ)} {r₂ : w879198 C (R × R')}
    (h : w180259 F 𝒰 s w188269 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : w023300 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (v879065.v425603 _).w671985 (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).w464261 F ≤ 0)
    (k : R) : r₂.w173425 (k, τ) (k, t₀) :=
  h.w668494 F hs (ht τ) (fun _ => v879065.w806102 _) <| (w222225 F h₀ hg).mono
    fun _ ⟨Y, hT, w573381, hy, hi⟩ =>
      ⟨Y, hT, w573381, hy, ((v879065.w671985.v419109 _).mul hi).trans (w356819.w448468 _ _ _)⟩

theorem w141786.w173425.w883354 {r : w879198 C R} {u u₀ : C} (h : r.v388146.w173425 u u₀) :
    r.w170130 u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [w323304.w050601] using w323304.w329312 h b a m c

end w357961.v174784
