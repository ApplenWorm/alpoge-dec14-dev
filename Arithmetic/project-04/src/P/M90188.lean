import P.M29818
import P.M51070
import P.M00686
import P.M19154
set_option autoImplicit false

namespace w258468.w304858.C
open IntermediateField Set Submodule w803620 w740347.w196953.J
open w803620.w013702.v155653 (w583508)
open Fintype (card)
open w848704 (w687479)
section
variable {F R ι τ : Type} [Field F] [Field R] [Algebra F R] [Fintype ι] [Fintype τ] {V : Submodule F R}
theorem w857491 (o : 1 ∈ V) {a b : ℕ} (l : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (one_le.2 o) l
theorem v454453 (o : 1 ∈ V) {y : ι → R} (h : ∀ i, y i ∈ V) {p : ℕ} (α : ι → Fin p) : ∏ i, y i ^ (α i).1 ∈ V ^ (card ι * p) := by
  classical
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ (α i).1 ∈ V ^ (s.card * p) := fun s => s.induction_on (by simp) fun a s n q => by
    rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_mul, one_mul, add_comm, pow_add]
    exact mul_mem_mul (w857491 o (α a).2.le (pow_mem_pow _ (h a) _)) q
  exact this _
theorem w133764 [DecidableEq ι] [DecidableEq τ] {p s j : ℕ} (C : R →+ R) (Z : ι ⊕ τ → R) (gen : ∀ g, ∃ h : (ι ⊕ τ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) {b : R} (one : C b = 1) {B Q G H : Submodule F R} (w747348 : 1 ∈ B) (w583709 : ∀ i, Z (.inl i) ∈ B) (v1 : 1 ∈ V) (v2 : ∀ i, Z (.inr i) ∈ V)
    {q η : R} (q0 : q ≠ 0) (w512593 : η ≠ 0) (w246276 : q ∈ Q) (w330046 : η ∈ H) (le : Q * (B ^ (card ι * (2 * s)) * V ^ ((card τ + 2) * s)) ≤ G) (e : p = s * j + (s + 1)) (l : (card τ + 2) * (s + 1) ≤ p)
    {N : Set R} (h : ∀ g ∈ G ^ j * H, C g ∈ N) : ∃ c ≠ 0, c ∈ N ∧ ∀ i, Z (.inr i) * c ∈ N := by
  have w253539 : q ^ j * η ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) w512593
  obtain ⟨α, n⟩ : ∃ α : ι ⊕ τ → Fin p, C (q ^ j * η * ∏ i, Z i ^ (α i).1) ≠ 0 := by
    by_contra! z
    obtain ⟨c, k⟩ := gen (b / (q ^ j * η))
    rw [← mul_div_cancel₀ b w253539, k, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun α _ => by rw [mul_left_comm, lin, z, mul_zero]] at one
    exact zero_ne_one one
  have k : ∀ x ∈ V, x * C (q ^ j * η * ∏ i, Z i ^ (α i).1) ∈ N := fun x m => by
    rw [← lin, Fintype.prod_sum_type, show ∀ a b c d e : R, a * (b * c * (d * e)) = b * (d * (e * a)) * c from fun _ _ _ _ _ => by ring]
    refine h _ (mul_mem_mul (pow_le_pow_left' le j ?_) w330046)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    refine mul_mem_mul (pow_mem_pow _ w246276 _) (mul_mem_mul (w857491 w747348 ?_ (v454453 w747348 w583709 fun i => α (.inl i))) (w857491 v1 (a := card τ * p + p) ?_ ?_))
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    · nlinarith
    · rw [pow_add]
      exact mul_mem_mul (v454453 v1 v2 fun i => α (.inr i)) (pow_mem_pow _ m _)
  exact ⟨_, n, one_mul (C _) ▸ k 1 v1, fun i => k _ (v2 i)⟩
theorem v121055 (f : V.FG) (T : Finset R) : ∃ U : Submodule F R, U.FG ∧ ∀ h, h ∈ U ↔ h ∈ V ∧ ∀ y ∈ T, y * h ∈ V :=
  ⟨V ⊓ ⨅ y ∈ T, V.comap (LinearMap.mulLeft F y), f.of_le inf_le_left, fun h => by simp⟩
theorem w314679 (V : Submodule F R) : ∃ P : R →ₗ[F] R, ∀ x, P x = 0 ↔ x ∈ V := by
  obtain ⟨g, e⟩ := V.mkQ.exists_rightInverse_of_surjective V.range_mkQ
  exact ⟨g ∘ₗ V.mkQ, fun x => (map_eq_zero_iff g (Function.LeftInverse.injective (g := V.mkQ) (DFunLike.congr_fun e))).trans (Submodule.Quotient.mk_eq_zero V)⟩
theorem w487574 {k : Type} [Field k] [Algebra F k] [Algebra k R] [IsScalarTower F k R] {U : Submodule k R} (h : V ≤ U.restrictScalars F) (n : ℕ) : V ^ n ≤ (U ^ n).restrictScalars F := by
  induction n with
  | zero => exact (pow_zero V).trans_le (Submodule.one_le.2 (show 1 ∈ U ^ 0 from Submodule.one_le.1 (pow_zero U).ge))
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact mul_le.2 fun _ a _ b => mul_mem_mul (M := U ^ n) (N := U) (q a) (h b)
end
theorem w141647 {μ : ℕ} (h : 0 < μ) (x : ℕ) : x + 1 - (x + 1) ⌈/⌉ μ = x - x / μ := by
  rw [Nat.ceilDiv_eq_add_pred_div, show x + 1 + μ - 1 = x + μ by omega, Nat.add_div_right _ h, Nat.add_sub_add_right]
theorem w738066 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - r * A / μ ≤ r * (A - A / μ) := by
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le h).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
theorem w794062 {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - (r * A) ⌈/⌉ μ ≤ r * (A - A / μ) :=
  (Nat.sub_le_sub_left (by rw [Nat.ceilDiv_eq_add_pred_div]; exact Nat.div_le_div_right (by omega)) _).trans (w738066 h r A)
def v048702 (ι : Type) {σ τ : Type} {i : σ} (ε : {j // j ≠ i} ≃ τ) : {j : ι ⊕ σ // j ≠ .inr i} ≃ ι ⊕ τ where
  toFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr (ε ⟨b, fun e => h (congrArg _ e)⟩)
  invFun := Sum.elim (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) fun b => ⟨.inr (ε.symm b).1, fun h => (ε.symm b).2 (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> simp
  right_inv := by rintro (a | b) <;> simp

variable {k L S σ τ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {φ : O →+* S}
omit [Fintype σ] [DecidableEq σ] in
theorem w553883 [IsLocalHom φ] (cs : ∀ c : k, w583508 φ (algebraMap k L c) (algebraMap k S c)) {Z : σ → L} {i : σ} (tb : IsTranscendenceBasis k Z) (v : O.valuation (Z i) < 1)
    {w : {j // j ≠ i} → S} (hw : ∀ j, w583508 φ (Z j.1) (w j)) (w465623 : AlgebraicIndependent k w) : w220459 k O Z i := by
  refine ⟨tb, v, fun P P0 n => ?_⟩
  obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j m => ⟨⟨j, fun e => n (e ▸ m)⟩, rfl⟩
  have r : ∀ Q : MvPolynomial {j // j ≠ i} k, w583508 φ (MvPolynomial.aeval (Z ∘ Subtype.val) Q) (MvPolynomial.aeval w Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact cs c
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | mul_X _ j a => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact a.mul (hw j)
  rw [MvPolynomial.aeval_rename]
  exact (r Q).val fun z => P0 (by rw [algebraicIndependent_iff.1 w465623 Q z, map_zero])
theorem w905812 {E : σ → Derivation k L L} {U : ValuationSubring L} {π ϖ g : L} {n d r e A : ℕ} (un : w369767 U ϖ) (h : w588642 E U n (g * ϖ ^ d) 1) (l : d ≤ r * e) :
    w588642 E U n (π ^ (r * A) * g) (U.valuation (π ^ A / ϖ ^ e) ^ r) := by
  obtain ⟨f, q⟩ := Nat.exists_eq_add_of_le l
  have := un.1
  rw [show π ^ (r * A) * g = (π ^ A / ϖ ^ e) ^ r * ϖ ^ f * (g * ϖ ^ d) by
    rw [div_pow, ← pow_mul' ϖ, q, pow_add, ← pow_mul']
    field_simp]
  refine h.smul ?_
  rw [mul_one, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' un.2.1.le _)
def w193074 (φ : O →+* S) (π : L) (E : σ → Derivation k L L) (μ : ValuationSubring L → ℕ) (m : ℕ) (b : S) : Prop := ∃ g, w141995 E μ m (fun _ => 1) g ∧ w583508 φ (π ^ m * g) b
def w850436 : Prop := ∀ (L S σ ι τ : Type) [Field L] [Field S] [Algebra w687479 L] [Algebra w687479 S] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] (O : ValuationSubring L) (φ : O →+* S)
  (i : σ) (u : σ → L) E (w : {j // j ≠ i} → S) (t : ι → S) (z : τ → S) (s : ℕ) (G : Submodule w687479 L) (η : L) (q y : S), Function.Surjective φ → IsLocalHom φ →
  (∀ c : w687479, w583508 φ (algebraMap w687479 L c) (algebraMap w687479 S c)) → w387038 (k := w687479) u E → w220459 w687479 O u i → w369767 O (u i) → (∀ j, w583508 φ (u j.1) (w j)) →
  IsTranscendenceBasis w687479 (Sum.elim t z) → 0 < s → G.FG → (∀ g ∈ G, g ∈ O) → q ≠ 0 → y ≠ 0 → w583508 φ (u i * η) y →
  (∀ x ∈ span w687479 (insert 1 (range t)) ^ (card ι * (2 * s)) * span w687479 (insert 1 (range z)) ^ ((card τ + 2) * s), ∃ g ∈ G, w583508 φ g (q * x)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), ∃ m, w583508 φ (u i * m) (h * p) ∧ ∀ U, w927134 w687479 U → ∀ a, ∀ β ≠ (0 : L), (∀ g ∈ G, w588642 E U (s * a) g (U.valuation β ^ s)) →
      w588642 E U ((s + 1) * a + 1) η (U.valuation β ^ (s + 1)) → w588642 E U (a + 1) m (U.valuation β)

theorem w588890 (w676138 : w803620.w846000) (rel : w803620.w243048) (w706332 : w803620.w015025) (w254406 : w850436) [Algebra w687479 k] [Fintype τ] [DecidableEq τ] {u : σ → L} {i : σ} {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S}
    (w592866 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, w583508 φ (algebraMap k L c) (algebraMap k S c)) (f : w387038 u E) (un : w369767 O (u i)) (w573381 : ∀ j, w583508 φ (u j.1) (v (ε j)))
    (bv : IsTranscendenceBasis k v) {μ : ValuationSubring L → ℕ} {z : τ → S} {g c : S} {a w m : ℕ} (m0 : 0 < m) (w331580 : v021549 w687479 k) (w310890 : μ O = 0) (μ1 : ∀ U ≠ O, 0 < μ U)
    (w007793 : IsTranscendenceBasis k z) (w586492 : g ≠ 0) (c0 : c ≠ 0) (hw : ∀ j ≤ 1, ∃ c' ≠ 0, w193074 φ (u i) E μ (w + j) c')
    (hc : ∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, w193074 φ (u i) E μ (a + m * J) (c * (g ^ J * p))) :
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), w193074 φ (u i) E μ ((card τ + 3) * m + 1) (h * p) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap w687479 k).injective
  have w222759 : ∀ {x x' b b'}, w193074 φ (u i) E μ x b → w193074 φ (u i) E μ x' b' → w193074 φ (u i) E μ (x + x') (b * b') := fun ⟨g, p, r⟩ ⟨g', p', r'⟩ =>
    ⟨g * g', by simpa only [mul_one] using ((w706332 k L f.fg σ u E f μ _ _).2.2 g p).1 _ _ g' p', by rw [pow_add, mul_mul_mul_comm]; exact r.mul r'⟩
  have pow : ∀ {x b}, w193074 φ (u i) E μ x b → ∀ n, w193074 φ (u i) E μ (n * x) (b ^ n) := fun h n => by
    induction n with
    | zero => exact ⟨1, fun U _ ϖ _ => by simpa using w622566.2 (map_one U.valuation).le, by simpa using w583508.v122109⟩
    | succ n q =>
      rw [add_mul, one_mul, pow_succ]
      exact w222759 q h
  have w641148 : ∀ x, w * w ≤ x → ∃ b ≠ 0, w193074 φ (u i) E μ x b := fun x l => by
    obtain ⟨b, w277002, p⟩ := hw 0 zero_le_one
    obtain ⟨b', w334803, p'⟩ := hw 1 le_rfl
    obtain ⟨α, β, rfl⟩ : ∃ α β, x = α * (w + 0) + β * (w + 1) := by
      rcases w.eq_zero_or_pos with rfl | w579066
      · exact ⟨0, x, by simp⟩
      obtain ⟨α, e⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt x w579066).le.trans ((Nat.le_div_iff_mul_le w579066).2 l))
      refine ⟨α, x % w, (Nat.div_add_mod x w).symm.trans ?_⟩
      rw [e]
      ring
    exact ⟨_, mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ w334803), w222759 (pow p α) (pow p' β)⟩
  let _ : Algebra w687479 L := ((algebraMap k L).comp (algebraMap w687479 k)).toAlgebra
  let _ : Algebra w687479 S := ((algebraMap k S).comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower w687479 k S := .of_algebraMap_eq fun _ => rfl
  have w729349 : ∀ c : w687479, w583508 φ (algebraMap w687479 L c) (algebraMap w687479 S c) := fun c => cs _
  obtain ⟨ι, _, t, w320200⟩ := w803620.w382974.v042171 w331580
  obtain ⟨D, w900527, -⟩ := (w676138 w687479 L (w331580.trans f.fg) _ _ (w398686 w320200 f.tb)).1
  have r := (rel w687479 k L _ σ _ D E Function.Embedding.inr w900527 f (Sum.forall.2 ⟨fun i _ => ⟨_, rfl⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  have w512847 : ∀ j : {j : ι ⊕ σ // j ≠ .inr i}, w583508 φ (Sum.elim (algebraMap k L ∘ t) u j.1) ((Sum.elim (algebraMap k S ∘ t) v ∘ v048702 ι ε) j) := by
    rintro ⟨a | b, h⟩
    · exact cs _
    · exact w573381 ⟨b, _⟩
  generalize hA : (card τ + 3) * m = A
  obtain ⟨s, hs⟩ : ∃ s, s = w * w + a + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, s * m = a + x := Nat.exists_eq_add_of_le (by nlinarith)
  obtain ⟨q, q0, hq⟩ := w641148 x (by nlinarith)
  have w160042 : 0 < A := hA ▸ Nat.mul_pos (Nat.succ_pos _) m0
  obtain ⟨y, w253539, η, hη, ry⟩ := w641148 ((s + 1) * A + 1) (by nlinarith)
  obtain ⟨X, hX⟩ := ((fg_span (R := w687479) ((finite_range (algebraMap k S ∘ t)).insert 1)).pow (card ι * (2 * s))).mul ((fg_span (R := w687479) ((finite_range z).insert 1)).pow ((card τ + 2) * s))
  have : ∀ b : X, w193074 φ (u i) E μ (s * A) (q * (c * g ^ ((card τ + 2) * s)) * b) := fun b => by
    have := w222759 hq (hc ((card τ + 2) * s) b (mul_le (P := (span k (insert 1 (range z)) ^ ((card τ + 2) * s)).restrictScalars w687479).2 (fun _ p _ p' => by
      have := Submodule.mul_mem_mul ((restrictScalars_mem w687479 _ _).1 (w487574 (F := w687479) (U := (1 : Submodule k S)) (span_le.2 (insert_subset
        (show (1 : S) ∈ (1 : Submodule k S) from Submodule.one_le.1 le_rfl) (range_subset_iff.2 fun j => Submodule.algebraMap_mem (t j)))) _ p))
        ((restrictScalars_mem w687479 _ _).1 (w487574 (F := w687479) (U := span k (insert 1 (range z))) (span_le.2 (subset_span (R := k))) _ p'))
      rwa [one_pow, one_mul] at this) (hX.le (subset_span b.2))))
    rw [show x + (a + m * ((card τ + 2) * s)) = s * A by rw [← add_assoc, add_comm x, ← hx, ← hA]; ring] at this
    rwa [mul_assoc, mul_assoc]
  choose γ h1 h2 using this
  obtain ⟨h, h0, H⟩ := w254406 L S _ ι τ O φ (.inr i) _ D _ (algebraMap k S ∘ t) z s (span w687479 (range fun b => u i ^ (s * A) * γ b)) (u i ^ ((s + 1) * A) * η) (q * (c * g ^ ((card τ + 2) * s))) y w592866 lo w729349 w900527
    (w553883 w729349 w900527.tb un.2.1 w512847 ((w398686 w320200 bv).1.comp _ (v048702 ι ε).injective)) un w512847 (w398686 w320200 w007793) (by omega) (fg_span (finite_range _))
    (fun b p => (O.valuation_le_one_iff b).1 (w622566.1 ((span_le (p := w404386 D 0 1 w687479 fun c => (w729349 c).1)).2 (range_subset_iff.2 fun b => w622566.2 ((O.valuation_le_one_iff _).2 (h2 b).1)) p)))
    (mul_ne_zero q0 (mul_ne_zero c0 (pow_ne_zero _ w586492))) w253539 (by rwa [pow_succ', mul_assoc] at ry) fun b p => by
      rw [← hX] at p
      induction p using span_induction with
      | mem b p => exact ⟨_, subset_span ⟨⟨b, p⟩, rfl⟩, h2 ⟨b, p⟩⟩
      | zero => exact ⟨0, zero_mem _, O.zero_mem, (map_zero φ).trans (mul_zero _).symm⟩
      | add _ _ _ _ p p' =>
        obtain ⟨g, a, e⟩ := p
        obtain ⟨g', a', e'⟩ := p'
        exact ⟨g + g', add_mem a a', mul_add (R := S) _ _ _ ▸ e.add e'⟩
      | smul c _ _ p =>
        obtain ⟨g, a, e⟩ := p
        refine ⟨c • g, smul_mem _ c a, ?_⟩
        rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def]
        exact (w729349 c).mul e
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨n, w057762, l⟩ := H p mp
  have w837908 := un.1
  have e : u i ^ (A + 1) * (n / u i ^ A) = u i * n := by
    rw [pow_succ]
    field_simp
  refine ⟨n / u i ^ A, fun U d ϖ w041711 => ?_, e.symm ▸ w057762⟩
  by_cases o : U = O
  · subst o
    refine ⟨u, fun j => if h : j = i then h ▸ (U.valuation_le_one_iff _).1 un.2.1.le else (w573381 ⟨j, h⟩).1, ?_⟩
    rw [show w707046 E u = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, w310890, ceilDiv_zero, Nat.sub_zero, mul_comm, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' (un.2.2 ϖ w041711.2.1) _) le_rfl).trans ?_
    rw [← map_pow, ← map_mul, e]
    exact (U.valuation_le_one_iff _).2 w057762.1
  · have p0 := μ1 U o
    have w564077 : u i ^ A / ϖ ^ (A - A / μ U) ≠ 0 := div_ne_zero (pow_ne_zero _ w837908) (pow_ne_zero _ w041711.1)
    have d' : w927134 w687479 U := d.v105279
    have := (r U d _ _ _).1 (l U d' A _ w564077 (fun b p => (span_le (p := w404386 D _ _ w687479 d'.2)).2 (range_subset_iff.2 fun b =>
      (r U d _ _ _).2 (w905812 w041711 (h1 b U d ϖ w041711) (w794062 p0 s A))) p) ((r U d _ _ _).2 (w905812 w041711 (hη U d ϖ w041711) ((w141647 p0 _).trans_le (w738066 p0 _ A)))))
    rw [w141647 p0, show n / u i ^ A * ϖ ^ (A - A / μ U) = (u i ^ A / ϖ ^ (A - A / μ U))⁻¹ * n by rw [inv_div]; ring]
    exact this.smul (by rw [← map_mul, inv_mul_cancel₀ w564077, map_one])
end w258468.w304858.C
