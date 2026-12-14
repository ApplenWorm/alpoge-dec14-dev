import P.M80123
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
variable {D : w063846} {w k c δ Y : ℕ} {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} {f g : w295602 D.n ℝ → ℂ} {Γ : Subgroup (w473129 D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (w119390 D) B] [IsScalarTower ℂ (w119390 D) B] [Algebra.IsIntegral (w119390 D) B]
  [FaithfulSMul (w119390 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (w119390 D) B Q) = eval (t ^ w • s x) Q) (w579066 : 0 < w)
  (w694113 : ∀ k f, w380327 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : w816164 D Γ Y)
include e1 e2 w579066 w694113 l
end
theorem w671027 (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w130284 : v783488.w832119) (w419095 : w624951.w190434) (w925231 : w006228) (bp : w052711) (fs : w569026.w219593) (w022695 : w150510)
    (d0 : w010761) (h0 : E.v019152) : w902960 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := w022695 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : w399838.w930260.w497977 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .v376620 <| show w497977 _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f w233073 hn w910061 l a li => ?_⟩
  obtain ⟨w, r, w579066, w247127, z, f₁, b₁⟩ := H₁ D X hn w233073 w910061.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, w624511, w886459⟩ := w234021 lv fs three_pos dvd_rfl w579066 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, w694113⟩ := w318689 w924829 w579066 (fun i => (s1 i).1) s2
  replace w694113 := fun k f (q : w380327 D Γ 1 k f) => w694113 k f (w484330.1 q).1 (w624511 Γ Y k _ l (w637111 q w))
  have dg := fun f => @w319861 D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w579066 w694113 l lv cn w130284 w925231 w419095 s1 (v892529 e1 e2 w579066 w694113 l (c := c₂) (fun y m =>
    (H₂ D X hn w233073 w910061.2.2.2.2.1 3 w s three_pos dvd_rfl w579066 s1 (fun k f => w886459 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((w902096 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => w780255 s1 (fun k j f => H₃ D ι X k j f w233073 hn w910061) rfl)
  have en : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | w271445
  · exact Nat.zero_le _
  have a' : ∀ i, w380327 D Γ 1 (w * k) fun x => f i x * f ⟨0, w271445⟩ x ^ (w - 1) := fun i => by
    rw [w766485 w579066]; exact w370546 (a i) (w637111 (a _) _)
  choose b hb using fun i => w694113 _ _ (a' i)
  have w779527 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, w271445⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (w768924 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((w403806 w924829 _ (w484330.1 (w724403 a u)).1 _ (w484330.1 (w637111 (a ⟨0, w271445⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (w779527 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, w271445⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (w724403 a' u) (w779527 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w247127.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, w042049⟩ := w624511 Γ Y k _ l (w724403 a' u)
  have := e1 _ 0 fun x t => (w750584 (f := fun x => ∑ i, u i * (f i x * f ⟨0, w271445⟩ x ^ (w - 1))) e2 (w779527 u) P x t).trans
    ((w443571 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (w042049 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end w581521.w926680.J
