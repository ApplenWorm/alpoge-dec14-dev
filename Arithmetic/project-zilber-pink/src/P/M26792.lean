module
public import P.M92911
public import P.M45933
public import P.M63955
public import P.M90789
public import P.M12300

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w940259

open Classical in
theorem w099983 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    w926984 p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      w926984 p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have w418518 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, w418518]
    simp
  have key := w678198 (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply w771558
  intro v w573381
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 w573381
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end w940259

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup w328301} [Fintype G]

theorem w667503 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 (v908891 (E 0) (E 1))) :
    w.v886128.v896483 P n ![a, c] E =
      (w.core P).v133105 (w255659 (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).v133105 (w255659 (w.sys P h7) n c (T.w311448 P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.w927159 P n * (T.v674267 P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.w898552 hIn hP hn).1.mul ?_
    have h := T.w663480 (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.v674267 P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.w311448 P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [w883580.Field.v690086.w178017.w874671.w311448, hu']
  rw [h2, w883580.Cone.w865065 (w.sys P h7) hc u (w369767.snd hE)]
  simp only [w883580.w178017.v896483, w352282.w540025, w883580.w178017.v439092, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem w333719 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : w849085 n om)
    {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 (v908891 (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (w115161 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (w561876 : ∀ b : Bool × (w.D → Fin H'), T.v272779 (w.w716396 β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (w926297 : (T.w226157 (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x).w767388 P) :
    (T.w226157 (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x).w747386 P (w.A.res P)
        (w.v886128.v896483 P n ![om, om] E) =
      (w.core P).v133105 (((k : ℝ) * t).toNNReal⁻¹ •
        (w504988 (P : ℕ) (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G)
          (v893965.w733407 (w.sys P h7) n om (E 0) (T.w311448 P n (E 1)) t e (w.w451229 Y N') G (T.v080436 β N' ∘ w.w716396 β))
          (T.w400846 β hk x)).v892529 ((0 : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ)))) := by
  set D := T.w226157 (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x with w134855
  set x' := T.w400846 β hk x with hx'
  have w572634 : P ∈ w.w467740 := hIn hP
  set c : Fin k → ℤ := fun j => T.v276258 P n (w.w716396 β (x' j).1) with hc
  set w593291 : w637941 P := (((T.w927159 P n).val : ℕ) : w637941 P) with w533077
  have w101753 : ∀ j, D.w858857 j = !![1, -T.v272779 (w.w716396 β (x' j).1); 0, 1] := fun j => rfl
  have w925635 : ∀ j, D.v272779 P j = ((w593291 * ((c j : ℤ) : w637941 P) : w637941 P) : OnePoint (w637941 P)) := by
    intro j
    simp [w064777.v272779, w101753, w178017.w102800, w572634, T.w122054 hIn hP hn, w533077, hc]
  have w336326 : w593291 ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.w898552 hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [w533077, CharP.cast_eq_zero_iff (w637941 P) (P : ℕ)] at h0
    have w860387 : Nat.Coprime (T.w927159 P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd w860387.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply w926297.1
    rw [w925635 a, w925635 b]
    exact congrArg (fun y : w637941 P => ((w593291 * y : w637941 P) : OnePoint (w637941 P))) hab
  have w394419 : ∀ j, v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G (x' j) =
      (((c j : ℤ) : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ))) := by
    intro j
    simp [v893965.w102199, v343061, hc]
  have hu := T.w667503 h7 hIn hP hn hom hom hE
  have w262054 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have w117999 : ∀ j, (w.A.res P).F (D.w491632 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : w328301) • w457746 (w.A.res P) (w.w451229 Y N')) := by
    intro j
    show (w.A.res P).F (((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : w328301).1) = _
    obtain ⟨I, hI⟩ := w497121 (w.w451229 Y N')
    have hps : ((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).v818032 := ⟨I, hI.v563462 w262054⟩
    rw [← w058570.w692932 _ _ hps, w058570.scale _ _ _ hθ.ne' ⟨I, hI⟩, w058570.w527087,
      w058570.v050755]
    rfl
  have w441061 : ∀ l, Setoid.ker (T.v080436 β N' l) = Setoid.ker (T.w174256 β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (w041822 L).injective.eq_iff
  have w707145 : ∀ l, (w.core P).v133105 (w851296 (w.core P).W' (T.v080436 β N' l)) =
      (w.A.res P).F (w142571.F (Setoid.ker (T.w174256 β N' l))) := by
    intro l
    have h := Core.w740514 (w.core P) (T.w746813 β (N' := N') l)
    unfold w851296 at h ⊢
    rw [w441061]
    exact h
  have hpj : ∀ j, D.w780036 j = w142571.F (Setoid.ker (T.w174256 β N' (w.w716396 β (x' j).1))) := fun j => rfl
  have w833458 : (fun j => t.toNNReal • ((w.v886128.v896483 P n ![om, om] E ⊞₂ (w.A.res P).F (D.w780036 j)) ⊞₂
      (w.A.res P).F (D.w491632 j))) = fun j => (w.core P).v133105
        (v893965.w733407 (w.sys P h7) n om (E 0) (T.w311448 P n (E 1)) t e (w.w451229 Y N') G (T.v080436 β N' ∘ w.w716396 β)
          (x' j)) := by
    funext j
    rw [w117999 j, hu, hpj j, ← w707145]
    simp only [v893965.w733407, w753808, Core.w460046, Core.w046540, Core.w436187, w847150, Function.comp]
    rfl
  have w261708 : D.v272779 P = fun j => ((w593291 * ((c j : ℤ) : w637941 P) : w637941 P) : OnePoint (w637941 P)) := funext w925635
  unfold w064777.w747386 w504988
  rw [w865830, Core.w460046]
  congr 1
  rw [w261708]
  refine (w940259.w099983 (P : ℕ) w593291 w336326 (fun j => ((c j : ℤ) : w637941 P)) hinj
    (fun j => t.toNNReal • ((w.v886128.v896483 P n ![om, om] E ⊞₂ (w.A.res P).F (D.w780036 j)) ⊞₂
      (w.A.res P).F (D.w491632 j)))).trans ?_
  refine (w883580.w526083 (P : ℕ) (fun j => (((c j : ℤ) : w637941 P) : OnePoint (w637941 P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.v886128.v896483 P n ![om, om] E ⊞₂ (w.A.res P).F (D.w780036 j)) ⊞₂
      (w.A.res P).F (D.w491632 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).v133105 (w883580.w526083 (P : ℕ)
    (fun j => v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G (x' j)) c w394419 fun j =>
      v893965.w733407 (w.sys P h7) n om (E 0) (T.w311448 P n (E 1)) t e (w.w451229 Y N') G (T.v080436 β N' ∘ w.w716396 β)
        (x' j))).symm
  rw [w233226 (w.core P) c hinj]
  exact congrArg (fun z => w512847 (P : ℕ) c z 0) w833458

end w178017.w874671

end w883580.Field.v690086
