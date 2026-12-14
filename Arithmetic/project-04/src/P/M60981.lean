module

public import P.M34407

@[expose] public section

noncomputable section

namespace w439130.V.w618655.v074912

variable {G H K : ℕ → ℕ}

private lemma w501721 (hG : w767388 G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma w496146 (hG : w767388 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := w501721 hG x; simp only [id]; omega) h b

private lemma w016201 (hG : w767388 G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using w496146 hG hn b

private lemma w258581 (hG : w767388 G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := w501721 hG (G^[k] b)
    omega

private lemma w466590 (hG : w767388 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (w258581 hG 99 b))

private lemma w388959 (hG : w767388 G) {n : ℕ} (hn : 1 ≤ n) : w767388 G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (w016201 hG hn b)⟩

private lemma w006690 (hG : w767388 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ w126701 G b :=
  w496146 hG (w466590 hG hi b) b

private lemma w464388 (hG : w767388 G) (b : ℕ) : G b ≤ w126701 G b := by
  simpa using w006690 hG (i := 0) (Nat.zero_le 9) b

private lemma w858522 (hG : w767388 G) : w767388 (w126701 G) :=
  ⟨fun a _ hab => (w496146 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (w464388 hG b)⟩

private lemma v322864 (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma w701292 (hK : w767388 K) (h : ∀ b, H b ≤ K b) (b : ℕ) : w126701 H b ≤ w126701 K b :=
  (v322864 hK.1 h _ b).trans (w496146 hK (v322864 hK.1 h 99 b) b)

private lemma w059522 (hG : w767388 G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨w388959 hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem w355334 : w880038 := by
  intro w496484 w129731 count dependent w931326 w488439 w022755 cramer w996082 quot span simple deriv norm
    w232151 w510258 etale w464224 w906852 integral w151690 G G' w513829
  obtain ⟨hG, hTop⟩ := w513829
  have hJ1 := w858522 hG
  have hJ2 := w858522 hJ1
  have w387085 := w059522 hG
  have w975355 := w059522 hJ2
  have w641896 : ∀ j ≤ 9, ∀ i, v383889 1 G^[99 ^ j] (w126701 (w126701 G))^[99 ^ i] := fun j hj i =>
    ⟨w388959 hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (w701292 hJ1 (w006690 hG hj) b).trans
        (w016201 hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have w050647 : ∀ i ≤ 8, Lift (w126701 (w126701 G))^[99 ^ i] G' := fun i hi =>
    ⟨(w975355 i).1, fun b => ((w975355 i).2 b).trans
      ((w006690 hJ2 (by omega) b).trans (hTop b))⟩
  have w923242 : v383889 1 G^[99 ^ 1] G' :=
    ⟨w388959 hG (by norm_num), fun b => (w701292 hJ1 (w006690 hG (by norm_num)) b).trans
      ((w464388 hJ2 b).trans (hTop b))⟩
  have w729130 := w496484 _ _ (w387085 0)
  have w082883 := count _ _ (w387085 0)
  have w542061 := dependent _ _ (w387085 1) w729130 w082883
  have w851221 := w496484 _ _ (w387085 2)
  have w224937 := w931326 _ _ (w387085 2) w542061
  have w656608 : ∀ i, v801307 (w126701 (w126701 G))^[99 ^ i] := fun i =>
    w129731 _ _ (w641896 1 (by norm_num) i) w729130
  have w768502 := w464224 _ _ (w641896 3 (by norm_num) 5) w851221 w224937
  have w283496 := w496484 _ _ (w975355 0)
  have w679074 := w496484 _ _ (w975355 1)
  have w244269 := count _ _ (w975355 1)
  have w725997 := w488439 _ _ (w975355 1)
  have w889703 := cramer _ _ (w975355 1) w283496 (w656608 1)
  have w279649 := w496484 _ _ (w975355 2)
  have w315259 := count _ _ (w975355 2)
  have w444840 := w488439 _ _ (w975355 2)
  have w010539 := dependent _ _ (w975355 2) w679074 w244269
  have w464815 := w022755 _ _ (w975355 2) w725997
  have w672800 := cramer _ _ (w975355 2) w679074 (w656608 2)
  have w293764 := w996082 _ _ (w975355 2) w679074 w889703
  have w311901 := w496484 _ _ (w975355 3)
  have w308926 := count _ _ (w975355 3)
  have w613227 := dependent _ _ (w975355 3) w279649 w315259
  have w685421 := w022755 _ _ (w975355 3) w444840
  have w349226 := cramer _ _ (w975355 3) w279649 (w656608 3)
  have w237517 := w996082 _ _ (w975355 3) w279649 w672800
  have w419842 := quot _ _ (w975355 3) (w656608 3) w010539 w464815 w293764
  have w590497 := w496484 _ _ (w975355 4)
  have w945016 := count _ _ (w975355 4)
  have w390497 := simple _ _ (w975355 4)
  have w615593 := dependent _ _ (w975355 4) w311901 w308926
  have w231259 := w931326 _ _ (w975355 4) w613227
  have w081583 := w022755 _ _ (w975355 4) (w488439 _ _ (w975355 3))
  have w063496 := cramer _ _ (w975355 4) w311901 (w656608 4)
  have w868575 := w996082 _ _ (w975355 4) w311901 w349226
  have w164704 := quot _ _ (w975355 4) (w656608 4) w613227 w685421 w237517
  have w112888 := w232151 _ _ (w975355 4) w308926
  have w717098 := span _ _ (w975355 4) w311901 (w656608 4) w613227 w349226 w237517 w419842
  have top := w050647 5 (by norm_num)
  exact ⟨w496484 _ _ top, w129731 _ _ w923242 w729130, dependent _ _ top w590497 w945016,
    w931326 _ _ top w615593, quot _ _ top (w656608 5) w615593 w081583 w868575,
    span _ _ top w590497 (w656608 5) w615593 w063496 w868575 w164704, simple _ _ top,
    deriv _ _ top w590497 (w656608 5) w390497, norm _ _ top (w656608 5),
    etale _ _ top w510258 w112888,
    integral _ _ top w906852 (w656608 5) w231259 w717098 w768502,
    w151690 _ _ top (w656608 5) w231259⟩

end w439130.V.w618655.v074912
