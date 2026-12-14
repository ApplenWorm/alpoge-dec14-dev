import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Module Real w439130.V.w618655 w374723

private lemma w814784 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w814784 h hb, he⟩

private lemma w620252 {n : ℕ} {X : w523590 n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.w012146 g u) :
    X.w012146 g' u :=
  ⟨fun l => w077248 h (hu.1 l), hu.2⟩

private lemma w801877 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.w597018 z e') : X.w597018 z e :=
  fun f hf => hz f (w077248 h hf)

private lemma w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w424165 hG) h b

private lemma w479527 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma w613754 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := w479527 v k.factorial
  have h2 := w479527 v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have w918091 : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma w267866.v939105 {K F : Type} [Field K] [Field F] (z : w267866 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold w267866.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma w016343 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {n : ℕ} (X : w523590 n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, w854558 g X.τ (u l)) :
    w854558 (G^[4] g) X.τ (w927390 X.D u) := by
  obtain ⟨w571516, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := w424165 hG
  have w023342 : ∀ a i, w854558 (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have w887369 : B.w889322 (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show w854558 (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (w571516 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (w571516 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : w854558 (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) w887369 (w077248 (hg g) (hu i))
    have h2 : w854558 (G g) X.τ (u i)⁻¹ := (w571516 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (w571516 B (G (G g)) _ _ h1 (w077248 (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard w023342

theorem w949724 : w245509 := by
  intro hPL G G' hL hS hV hI hA w045178 s n m X b F E _ _ _ _ z v hO hm hz w573381 hb
  have hG := hL.1
  have w571671 : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (w496146 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.w597018 z (G^[k] s) := fun k hk => w801877 (w571671 k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => w613754 v (w571671 k hk) w573381
  obtain ⟨u₁, c₁, hu₁, w789555, w869464, hineq⟩ := w045178 s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases w869464 with ⟨rfl, hunit⟩ | w844735
  swap
  · exact ⟨u₁, c₁, w620252 (w571671 1 (by norm_num)) hu₁, Or.inr w844735, hineq⟩
  by_cases w264725 : ∀ x, w854558 (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, w620252 (w571671 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) w264725⟩, hineq⟩
  push Not at w264725
  obtain ⟨x, hx, hx1⟩ := w264725
  have hs : s ≤ G s := w424165 hG s
  have w977943 : w678714 (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, w313682, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => w077248 hs (hw l), w313682⟩
  obtain ⟨u', c, hu', w742930, w579075, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x w977943 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (w496146 hG (by norm_num : 0 ≤ 2) s)
  have w711671 : w854558 (G^[6] s) X.τ (w927390 X.D u') := by
    have := w016343 hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have w925790 : n ≤ G^[6] s := hn₂.trans (w496146 hG (by norm_num) s)
  have w145949 : w854558 (G^[6] s) X.τ c := w077248 (w496146 hG (by norm_num : 2 ≤ 6) s) w579075
  obtain ⟨-, w713276, w682047⟩ := hV (G^[6] s) n X E z w925790 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have w100591 : z.val c ≠ 0 := (w713276 c hc0 w145949).1
  have hzw : z.val (w927390 X.D u') ≠ 0 := (w713276 _ hu'.2 w711671).1
  have hmul : z.val (w927390 X.D u₁) = z.val c * z.val (w927390 X.D u') := by
    rw [hvol]
    exact z.v939105 (hgen 6 (by norm_num) c w145949) (hgen 6 (by norm_num) _ w711671)
  have w005232 : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (w682047 (Fin n) u₁ fun l => w077248 (w496146 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using w925790) c w742930 w145949
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) w005232
  obtain ⟨a, ha⟩ := w789555 _ hcF
  have w389330 : 0 ≤ w877358.w370835 (.inr v : w877358 E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have w462311 : w877358.w625083 (.inr v : w877358 E) (z.val ∘ u') ≤ w877358.w370835 (.inr v : w877358 E) := by
    unfold w877358.w625083
    split_ifs
    · exact le_rfl
    · exact w389330
  have hch₁ : w877358.w625083 (.inr v : w877358 E) (z.val ∘ u₁) = 0 := by
    unfold w877358.w625083
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + w877358.w625083 (.inr v : w877358 E) (z.val ∘ u'),
    w620252 (w571671 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact w100591 ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have w890153 : X.v535315 z (.inr v) u₁ =
        X.v535315 z (.inr v) u' + (log (v (z.val c)) + w877358.w625083 (.inr v : w877358 E) (z.val ∘ u')) := by
      simp only [w523590.v535315, hch₁, w877358.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 w100591) ((map_ne_zero v).2 hzw)]
      ring
    rw [← w890153]
    simpa using hineq

end w439130.w705092.Cone
