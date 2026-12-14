import P.M54950

open Filter
open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w357961.w560388 w903466
open w439130.w181769 (v080436 v594492 w485201)
open w439130.E.w999802 (w875686 v732368 w302649 v559251)

namespace w272270

variable [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]

theorem v493944 (num : w999802.w826989) (zero : w999802.w189056) (succ : w999802.w893764)
    (small : w999802.w625417) (𝒮 : w439130.w181769.w889322 A n 10 s) (hA : d.w339979 C) (adm : v732368 n 6 s)
    (w042600 : ∀ p, w875686 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : w131897 → ℤ) (hV : w323743 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 (ex n j)) :
    ∃ y, IsRat d y (v594492 s + 1) (s.lam ^ 256) ∧ w439130.w181769.w076961 𝒮 (w485201 s 6) (w485201 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := w439130.w181769.w412563.1 w439130.w181769.w580555 s adm.ok
  have e : ((s.w900349 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : v873289 (𝒮 p).W) (L : w057328 D (w439130.w181769.v066965 s) s.w900349), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact w042600 p
  choose D L link using low
  let T : w302649 6 𝒮 := ⟨D, L, fun p => (w481693 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → v559251 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end w272270

theorem w354107 : w272270 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm w042600 j hj z hz hz'
  have facts := w439130.w181769.w412563.1 ((w439130.w181769.v412612 (n := n) hA (le_refl 10)).and
    ((w439130.w181769.w904956 n (C₀ := 10) (by omega)).and ((w439130.w181769.w537993 n (C₀ := 10) (by omega)).and
    ((w439130.w181769.w639933 1 6 (w439130.w181769.w056155 (by norm_num)) (by have := adm.exponent; omega)).and
    (w439130.w181769.w705811.and (w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num)))))))) s adm.ok
  obtain ⟨w592256, w104601, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, w513829⟩ := facts
  have hL := w355114 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.v929462 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) w513829])) (one_le_pow₀ w513829)) hbase
  have size : Real.exp z ≤ s.v115716 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.w637976 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.v929462 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.w637976, Real.exp_log (by linarith)]
      _ ≤ (s.v929462 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := w272270.v493944 num zero succ small 𝒮 hA adm w042600 hj _ (w104601 z _ hz hL)
    fun ω => (w592819 (by linarith) 0 ω).trans size
  exact w592256 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.w907751 j hj).eqv, (𝒮 p).T.w515524 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end w439130.E.w969710
