import P.M62180
import P.M08147
import P.M43995
import P.M81235
import P.M75054
import P.M88900
import P.M42227
import P.M92978
import P.M63969
import P.M93410
import P.M85664

namespace w439130.w906888
open w357961 w357961.w075803 w439130.E w439130.E.w541061
open w357961.w560388 (w816080)
open w357961.w560388.w779380 (w756867)

variable {T : w673368} {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : w080701.w630197 p} {A : Type} [Fintype A]

theorem w132419 (L : w182208 T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : v724991 T s m) (w350140 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : w672285 W T.n) (Z : A → w131897 → ZMod (p ^ T.n)) (wr : G.w536022 T.dep → A → v608917 p) (σ : ℝ)
    (Y : T.V → T.ι → v608917 p) (hY : Y T.o = 0)
    (w918993 : ∀ x ∈ w395860 T s, |w919496.val (x.eval L.val) -
      w919496.val ((x.map (G.v995607.map fun v : w300491 T => Y v.1)).eval (w130487 ξ Z wr σ))| ≤
        w756867 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.w017769 T (fun x x' => w919496.rel (w914613 ξ Z wr σ s Y x) (w914613 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have w168678 := w727035.w810399 w727035.w734330
  have w422018 := w572507 w168678 w637066 w013403 w038118 w750376 w831984 w727035.w826203
  have hPl := w412570 w168678 w422018 w038118 w013403 w750376 w831984 w727035.w826203 w727035.w531168
  have hR := w317327 hPl w727035.w734330 w038118 w013403 w750376 w727035.w303509
    w727035.w525536 w831984 w727035.w826203 w727035.w531168
  have hrd := w164913 L hH hε le_rfl ξ Z wr σ Y hY w918993
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have w693142 := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨w579870, w110546⟩ := w350140 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := w618899 f hf
    exact ⟨mul_nonneg w579870 hg0, (mul_le_mul w110546 hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨w819175, hC⟩ :=
    w483629 r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, w367731⟩ := hrd r hr
  have ht := w915868 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w919496.rel (w914613 ξ Z wr σ s Y r.S) (w914613 ξ Z wr σ s Y f.P))
    (fun f => w919496.rel (w914613 ξ Z wr σ s Y r.S)
      (w914613 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (w919496.rel (w914613 ξ Z wr σ s Y r.S) (w914613 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 w367731 w693142
  exact ht.trans (add_le_add le_rfl (w739605 T.k m _ r.γ s.N hk hH.k hH.w098071 w819175 hC w528902 w369475))

end w439130.w906888
