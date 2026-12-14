import P.M60517
import P.M98012
import P.M95768

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962 w467740)

open LieAlgebra LieModule in
theorem v094498 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases w253539 : y = 0
    · exact ⟨0, by simp [w253539]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => w253539 (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem v485831 (sp : w792789) : w028416 := by
  intro D y cm A B h
  have hd := fun a => w566471.w154488 (a := a) cm.1
  have w222759 : D.v804134 y ≤ D.w481399 (D.v804134 y) := fun a m => w860166.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, w780697⟩, w382937⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (w295602 D.n ℚ))
    {U | D.v804134 y ≤ U ∧ U ≤ D.w481399 U} ⟨_, le_rfl, w222759⟩
  have hU : ∀ a ∈ D.w481399 U, w776185 D y a := fun a m => (hd a).1 (w860166.2 fun x k => w860166.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (w780697 (k x m))) (by
        rw [v027078, v286093.w330584, congrArg₂ dotProduct (w605519 a x) rfl, neg_dotProduct, w519622, w860166.1 (w780697 (k x m)) x m]; simp)) i)
    by_contra q
    refine w382937 (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => w860166.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [w512220, w758509, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, w860166.1 (w780697 i') w j', w567354, w605519 w a, c w j', c z i']
  letI := LT.w797567 D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.w881889 D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : w427199 D.n ℚ) x, M.map κ *ᵥ v337716 (w729349 x) = v337716 (w729349 (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, v337716, w729349, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (v337716 (w729349 x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, v337716, w729349])).trans
    (w895498 D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : w295602 D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (v337716 (w729349 x)) = 0) → ∀ x ∈ v015092 U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have w085426 : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (w605519 _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, w860166.1 (w780697 k) z j]; ext; simp [v337716, w729349]) x i))
  have k : ∀ M : w427199 D.n ℚ, (∀ a, w776185 D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ v015092 U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (w780697 j))).1]; ext; simp [v337716, w729349]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ w447472 D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (v337716 (w729349 w)) = ad D.L ℂ (v337716 (w729349 w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (w780697 j))).2]) ) x i))⟩
  have := v094498 ⟨v015092 U, fun i j => (w085426 _ i _ j).symm.subst (motive := (· ∈ v015092 U)) (zero_mem _)⟩ w085426 (fun z q => w101330.2 fun φ => n _ fun x i => by
      have := w101330.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [w605519, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ v337716 (w729349 x)))
      rw [w605519 z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem w222755 {n : ℕ} (φ : w691908 →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (g : w427199 n w691908) : (w693447 A * g).map φ = A * g.map φ ∧ (g * w693447 A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, w693447, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem w028733 {n : ℕ} {g g' : w427199 n w691908} (h : ∀ φ ψ : w691908 →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ w691908
  have e : ∀ g : w427199 n w691908, ∃ s : Finset _, g = ∑ i ∈ s, b i • w693447 (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← w700150, ← w700150, h]) _).smul_right _
theorem w863670 (w654577 : w700457) (w723876 : w028416) {D : w063846} {C : D.v410370} {σ τ y u v} (cm : D.w296332 y) (m : C.w180751 σ y y u) (m' : C.w180751 τ y y v) :
    ∀ N, 0 < N → w217210 N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.w180751 σ y y u → ∀ (φ : w691908 →ₗ[ℚ] ℚ) a, w776185 D y a → (v080706 u - 1).map φ *ᵥ a = 0 ∧ Commute ((v080706 u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (v674970 D (w964141 C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := w404253 a a
    have f := (w880908 w.c).1 ⟨d, A, A, p, e, e, fun N q i => w654577 D C σ y u m A (by
      rw [e, show w729349 ((d : ℚ) • a) = (d : ℝ) • w729349 a from funext fun i => by simp [w729349], mulVec_smul, show _ *ᵥ w729349 a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (w222755 φ _ _).1, ← (w222755 φ _ _).2, ← w418018, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (v080706 u - 1) *ᵥ w342685 a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize v080706 u - 1 = g at this
    simpa [mulVec, dotProduct, w342685, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := w028733 fun φ ψ => w723876 D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [w545402 ((w555095 m).mul (w555095 m')) ((w555095 m').mul (w555095 m)), w001372, w001372]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem w397363 (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem w332045 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) {D : w063846} (C : D.v410370) {y} (cm : D.w296332 y) : w851393 C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (w183156 w109143 w059456 w858088 C three_pos dvd_rfl cm i j)⟩

theorem w671804 : w929824 := by
  classical
  intro w109143 w059456 w858088 fr w654577 w723876 D C y p v cm hp
  have al := w332045 w109143 w059456 w858088 C cm
  obtain ⟨k, _, hk⟩ := w397363 (w992543 C 3 y)
  obtain ⟨t, ta, w085426⟩ := w411248 hp v.V v.lt k
  refine ⟨insert t (w992543 C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := w862610 w109143 three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := w619242 q j
  generalize Q ^ j = M at q'
  have o : C.w180751 (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (v286093.v834731 y).symm, fun _ _ => w608540⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.w180751 g.toRingEquiv y y u → C.w180751 g'.toRingEquiv y y u' →
      C.w180751 (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.w180751 g.toRingEquiv y y u ∧ C.w180751 g⁻¹.toRingEquiv y y u' ∧ w217210 M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := w862610 w109143 three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, w641549 (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := w085426 ⟨⟨⟨{g | ∃ u, C.w180751 g.toRingEquiv y y u ∧ w217210 M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using w587449 b d⟩⟩, _, o, w608540⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, w599583 b (w641549 (d M q'.1))⟩⟩ (w992543 C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have w042049 := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (w862610 w109143 w042049 (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (w340245 (w555095 e.1) w042049 (Dvd.intro_left _ rfl)).2
        (w825642 (Dvd.intro_left _ rfl) e.2)⟩, (v121985 hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', w917721 (w587449 (w917721 (w587449 (w863670 w654577 w723876 cm a c M q'.1) w608540) ?_) w608540) d⟩
        simpa only [mul_assoc, mul_one] using w587449 (w608540 (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact w917721 (w875217 fr m' m q'.1) c

theorem w023841 {T : w534253} {D : w063846} {o : w057085 T D} {g : T.G} {γ : w473129 D.n} (h : 1 * o.mat g = w277309 γ.1 * 1) (x : T.X) :
    v749107 (D' := D) o 1 (g • x) = v089970 γ (v749107 (D' := D) o 1 x) := (w485636 h x).trans (w149260 _ _)
theorem w702228 {T : w534253} {D : w063846} {o : w057085 T D} {g : T.G} {γ : w473129 D.n} {N : ℕ} {A} (l : w816164 (D' := D) o 1 N A) (h : 1 * o.mat g = w277309 γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.w499190 N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (w096662 (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem w279909 : w260795 := by
  classical
  intro w109143 w858088 w059456 w845117 sg fr ta st sp w059037 w338389 w592866 D C
  obtain ⟨T, o, m, is⟩ := w719260 w845117 C
  obtain ⟨w747348, w583709, -, -, w623347⟩ := w059037 T D D o 1 C m (w578897 D) is
  obtain ⟨ζ, w276667, w338389⟩ := w338389 T D D o 1 C m (w578897 D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, w889875⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := w747348 c cm.1
  replace r₀ := r₀ (w332045 w109143 w059456 w858088 C cm)
  refine w770691 (w283471 (sg T m o.can.1) (w283471 ((sp T m m).2 x₀ r₀) (w336578 D.n three_pos))) ?_
  rintro p V hp - ⟨w113447, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := w592866 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, w322294⟩ : ∃ x, v749107 o 1 x = y ∧ m.v542217 w340002 x ∧ m.w300491 V x := by
    obtain ⟨x, rfl, r⟩ := w747348 y al.1
    obtain ⟨t, a, b⟩ := w895602 (r al) (((w583709 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, w199244 t x, b, a⟩
  refine ⟨insert ζ (s ∪ w992543 C 3 (v749107 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := w862610 w109143 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have w358612 := w722621 a3 (w619242 q j)
  have w098008 := w722621 a3 w358612
  obtain ⟨A, lv, l, w899098⟩ := w623347 _ w358612.1 (Dvd.intro _ rfl)
  have w368920 := ta T m V p w113447 A l (w899098 p hp w358612)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ w098008).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, w302158, w001209, co, mv⟩ := w338389 σ _ _ u₀ _ A (f ζ (by simp) w276667) k₀ w358612.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (w964141 C).tot _ σ _ _ u₀ w098008.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := w355095 k k'
  obtain ⟨g, hg⟩ := (w059037 T D D o 1 C m (w578897 D) is).2.2.1 _ _ (w508714 b).choose_spec
  have a := (is.w499190 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (w023841 hg x ▸ k') (w917721 c' c₀) fun i => (w193368 a i).trans (f _ (by simp) (w873009 r _)).symm
  have := w751940 (w702228 lv hg ((fr T m V p w113447 A).1 l.op l.le w368920 g a x ⟨w322294.smul a, w322294, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (w873009 r b) (w263381 w322294.1 t)) ((st T m V p w113447 A σ Φ x₀ l w368920 w302158 i w001209 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (w873009 r₀ _)).symm) b t).2.2 _ (w322294.smul a))
    rwa [map_sub (T.ev _), m1 b (m.w708764.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have w458786 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (w340245 (w555095 k) w098008.1 w458786).2 (w599583 (w825642 (Dvd.intro_left _ rfl) this) (w825642 w458786 (w917721 (w125699 (e _ w098008.1)) (w917721 c' c₀))))

theorem w606411 : w294251 := by
  classical
  intro w109143 w097175 sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have w358612 := Nat.mul_pos three_pos q0
  refine ⟨3 * q, w358612, w770691 sp fun p V hp _ sp h s y un => by_contra fun w706241 => ?_⟩
  obtain ⟨k, _, hk⟩ := w397363 (insert (C.ζ 3) s)
  obtain ⟨π, w794211, p0, p1, hπ⟩ := w405995 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, w851393 C y → w675108 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, w265173 V C (3 * q) (insert (C.ζ 3) s) y → ¬ w605271 (p := p) ⟨V, h⟩ C y → w675108 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u w706241 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => w706241 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := w810138.w557246.w420516 k (w810138.w557246.w329596 w810138.F.w094303) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => w246875 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u w706241 dp
      obtain ⟨α, b, k, w271599, le, w601501⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (w396265 w109143 w097175 k w358612 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (w340245 (w555095 m) (pow_pos w358612 2) d).2 (w825642 d (c 2))) (mt w601501 w706241) w271599) 2)
  obtain ⟨j, n, w⟩ := w834386 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 y un.1.1
  have dp : w675108 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := v447657 hp V h (al _ _ un.1 dp) (w810138.w557246.w351632 k w794211) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (w061898 (Finset.subset_insert _ _) un) w706241 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end w581521.w701186
