module
public import P.M80645
import all P.M24241
import all P.M20239

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.v819237
open _root_.w357961
open w903466 v767560 w080701 w159237
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}
  [W.IsDense] {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : w583508 W (j + 1)}

abbrev w417174 (p j : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v099498 (1 : w234091 p j) 0)
abbrev w679729 (p j : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v099498 (1 : w234091 p j) 1)

theorem w807657 (X Y : w131897 → ZMod (p ^ (j + 1))) :
    w339665 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [w339665]

theorem w636689 (X Y : w131897 → ZMod (p ^ (j + 1))) :
    w339665 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [w339665, ZMod.val_one]

theorem w440615 : w544493 j ((0 : ZMod p) : OnePoint (ZMod p)) = w135277 (v099498 (1 : w234091 p j) 0) := by
  show w135277 (v099498 (1 : w234091 p j) 0) + (0 : ZMod p) • w135277 (v099498 (1 : w234091 p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem w500985 (hq : O.Lift c γ q) {s : OnePoint (w702044 p)} (hs : s ∉ w592841 p ∨ ∃ t, v343061 p t = s) :
    let z := w741632 (q (w417174 p j)) (q (fun ω => w417174 p j ω + w679729 p j ω) ⊞₂ c • G.up (j + 1) (w679729 p j))
      (q (w679729 p j))
    w926984 p (w592841 p) z s ∈ w996485 G 1 ∧
      O.w779923 (w926984 p (w592841 p) z s) = w354868 O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : w209440 (1 : w234091 p j) := rfl
  have h₀ := w074154 h hG hq 1
  rw [← w440615] at h₀
  have h₁ := w444096 h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [w181664, w501155, w636689] at h₁
  exact w482450 h hG hq.w740982 hP h₀ h₁ (w172941 h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem w469351 (hq : O.Lift c γ q) {s : OnePoint (w702044 p)} (hs : s ∉ w592841 p ∨ ∃ t, v343061 p t = s) :
    let z := w741632 (q (w417174 p j) ⊞₂ c • G.up (j + 1) (w679729 p j)) (q fun ω => w417174 p j ω + w679729 p j ω)
      (q (w679729 p j))
    w926984 p (w592841 p) z s ∈ w996485 G 1 ∧
      O.w779923 (w926984 p (w592841 p) z s) = w354868 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := w220750 (1 : w234091 p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := w444096 h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [w181664, w501155, w807657] at h₀
  have h₁ := w074154 h hG hq g
  rw [b₀, e₀, w636689] at h₁
  have h₂ := w172941 h hG hq g
  rw [b₁, e₁] at h₂
  exact w482450 h hG hq.w740982 hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem w671180 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (w417174 p j) ⊞₂ q (w679729 p j)) ⊞₂ w181664 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ w996485 G 1 ∧
      O.w779923 u = O.Z.F (γ + γ) (w544493 j s) ⊞₂ O.Z.F γ (w544493 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨w977210, w292639, ind⟩ := w250976.1 (w418397 (w533845 (1 : w234091 p j))
    (s : OnePoint (ZMod p))).1
  have w344235 := O.w099306 h hG c
  have w985840 := hq.box h hG hq
  have shift := Le.v246168 hq.w228972.eqv hq.w228972.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (w533845 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (w986775 ind (hq.w228972.w252960 _ w977210) (hq.w228972.w252960 _ w977210) (w985840.w228972.w252960 _ w977210)
    (hq.w228972.eqv.v062926 w977210) (hq.w228972.eqv.v062926 w977210) (hq.w228972.eqv.v062926 w292639) (w344235.w228972.eqv.v062926 w292639)).2.2
  have e : u = w181664 (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (w417174 p j) ⊞₂ q (w679729 p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := w893720 h hG w985840 (hq.box h hG w344235) 1 s
  rw [e, hgr, add_zero]
  exact ⟨w352282.w669379 hu, rfl⟩

theorem w620530 (s : ZMod p) :
    let γ := (lo η l).toNNReal • w609296 η l
    dist (w344779 O γ 1 (w752374 p) s) (O.Z.F (γ + γ) (w544493 j s) ⊞₂ O.Z.F γ (w544493 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * v489123 η := by
  intro γ
  have w512593 := h.w512593
  have w173977 := h.w173977
  have w079641 := h.v596482
  have hγ : w485894 p γ := (w856684 η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have w579066 : 0 ≤ v489123 η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (v489123 η) ≤ ((w752374 p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [w087446, v489123, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * w609296 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (w970058 h).le]
  have pa := fun μ => w308274 h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → w485894 p a → w485894 p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (w609296 η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * v489123 η := fun hd ha ha' eq => by
    have b := w153329 O.Z (O.v008408 h hG) h hd ha ha' (c := η * l)
      (mul_pos w512593 (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ w247121 η l
      · rw [w486056 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos w512593 (by linarith : (0 : ℝ) < l),
          show v579514 η l - lo η l = 3 * η * l / 4 by simp only [v579514, lo]; ring]
      · simp [w974938 hw]
    simpa [mul_pow, Real.sq_sqrt w579066] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := w309234 (w618105 (1 : w234091 p j)) (s : OnePoint (ZMod p))
  rw [w269544 (O := O) hγ 1 (w752374 p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have w284285 := w484499 O.Z hd (w144198 hγ (w752374 p).card) (w336957 hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq w284285).trans
    ((add_le_add (bound (hd.ne_zero 0) (w144198 hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (w336957 hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, w087446, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem w132242 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • w609296 η l) q) (s : ZMod p) :
    let y : w583508 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (w926984 p (w592841 p)
        (w741632 (q (w417174 p j)) (q (fun ω => w417174 p j ω + w679729 p j ω) ⊞₂ y (w679729 p j)) (q (w679729 p j))) (v343061 p s))
      ((q (w417174 p j) ⊞₂ q (w679729 p j)) ⊞₂ w181664 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * v489123 η := by
  intro y
  have hγ : w485894 p ((lo η l).toNNReal • w609296 η l) := (w856684 η l).smul _
  obtain ⟨m₁, g₁⟩ := w500985 h hG hq (s := v343061 p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := w671180 h hG hq s
  rw [← O.w202994 h hG m₁ m₂, g₁, g₂, w862465]
  have T := w159237.v224196 O h hG 1
  rw [T.w933315 (w014851 (O := O) h hG hγ 1 (w752374 p) s) (T.w365343
    (w931390 O h hG 1 (hγ.add hγ) (w590469 1 (s : OnePoint (ZMod p))))
    (w931390 O h hG 1 hγ (w590469 1 OnePoint.infty)))]
  exact w620530 h hG s

end w357961.w534253.w357961.w560388.v819237
