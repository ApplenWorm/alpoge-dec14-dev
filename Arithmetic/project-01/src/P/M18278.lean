import P.M18148
import P.M74661
import P.M38388
import P.M97477
import P.M02366
set_option autoImplicit false

noncomputable section
open MvPolynomial w341306
namespace w675311.w650336
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (v288669 N L)}

theorem w791312 {k : Type} [Field k] (h : w887255 n d a b I) {φ : L →+* k} {x : Fin N → k} (o : w662836 I φ x) {s : k} (z : s ≠ 0) : w662836 I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [v206540.w443571 φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem v992182 (vb : w968928) {O : ValuationSubring L} {γ γ' : w915440 N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : w487496 n a b e I γ) (w947256 : w487496 n a b e' I' γ') (w457948 : w887255 n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : w623087 n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → w662836 I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : w371575 e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := w424436.w897455 O' li
  obtain ⟨hS', w341340⟩ := w424436.w281208 O'.subtype hS
  have fr : w012146 I φ x fun i j => O'.subtype (w i j) := ⟨w341340, by rw [w424436.w395834 w341340 hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨w802905, -, v1⟩ := r o fr
  refine v759039 hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' w947256 (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) w802905.1 i h1
    fun s z => h2 k φ O' _ hO (w791312 w457948 w802905 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open w693945 in
theorem v044035 (w582664 : w711768) (st : w519771) (mv : w582685) (w871141 : w326511) (vb : w968928) (w425014 : w346737) : w407628 := by
  intro N n d a b L _ O D I g w277002 hD m' n' w962180
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := w962180.1
  obtain ⟨e', γ', w947256, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, w338154⟩ := v418731 O l g
  obtain ⟨t', M', hM', w712942⟩ := v418731 O l g⁻¹
  have m : w887255 n d a b (move g I) := (w871141 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := w425014 N n d a b e e' L L (RingHom.id L) _ I γ γ' (w479638 t g) can w947256 (by rwa [w440550 st m])
    (by rw [w440550 st m, w440550 st m', w565159 w582664 mv m'])
  obtain ⟨c₁, r'⟩ := w425014 N n d a b e' e L L (RingHom.id L) I _ γ' γ (w479638 t' g⁻¹) w947256 can (by rwa [w440550 st m']) (by
    rw [w440550 st m, w440550 st m', w565159 w582664 mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := v992182 vb can w947256 m' hγ w962180 lo' w338154 (hM ▸ r)
  have h1 := v992182 vb w947256 can m hγ' n' lo w712942 (hM' ▸ r')
  have pr : (w479638 t' g⁻¹).val * (w479638 t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [w479638, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := v779970 st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨w802905, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨w538570, f2, v2⟩ := r' _ _ w802905 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((w479638 t' g⁻¹).val.map φ).mulVec (((w479638 t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have w490815 := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 w538570.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using w490815)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w277002.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have w694113 : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, w694113, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end w675311.w650336

namespace w675311

theorem w959655 : v119115 → w407628 := fun o => w650336.v044035 o.subst o.sat o.move o.w298628 o.w640657 o.ratio

end w675311
