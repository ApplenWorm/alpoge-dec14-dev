import P.M74285

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701

namespace w578497
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [Fintype Γ]

theorem w883080 {x y : (w131897 → Γ) → W.M.F} (h : ∀ E, w369767 E → x E = y E) (hy : w762319 y) : w762319 x where
  eqv g E hE := by rw [h E hE, h _ (hE.w205776 g), hy.eqv g E hE]
  w252960 E hE := h E hE ▸ hy.w252960 E hE

theorem w995287 [AddCommGroup Γ] {x y z : (w131897 → Γ) → W.M.F} (h : ∀ E, w369767 E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show w369767 fun ω => E ω + E' ω from (hE.w153800 id).v206528), h E hE.v206528, hy E E' hE]

theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  w252960 E hE := (hx.w252960 E hE).smul c

theorem w289471 {j : ℕ} (x : w583508 W j) : pre 1 x = w419586 x :=
  funext fun L => by simp only [pre, w419586, one_smul]

theorem w153544 {j : ℕ} (c : ℝ≥0) (x : w583508 W j) : pre c (fun E => c • x E) = fun E => c • w419586 x E :=
  funext fun L => by simp only [pre, w419586, w903466.w658576]

theorem w907193 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) (i j : ℕ) :
    v645221 L (i + 1) (j + 1) = w419586 (v645221 L i j) := by
  simp only [v645221]

theorem w035409 [NeZero p] [W.IsDense] (w135702 : w561869) {D : v873289 W} {η l : ℝ} (w484628 : w080701.w478944 p η l)
    (L : w057328 D η l) : ∀ i j, w762319 (v645221 L i j) ∧ Le (v645221 L i j) (w851296 W)
  | 0, j => ⟨(L.good j).w228972, (L.good j).w963061 w484628⟩
  | i + 1, 0 => ⟨(L.good 0).w228972, (L.good 0).w963061 w484628⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := w035409 w135702 w484628 L i j
    have h := w135702 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [w289471, one_smul] at h
    rw [w907193]
    exact ⟨h.1, h.2.1⟩

end w578497

open w578497 in
theorem w446698 (w528064 : w224931) (w135702 : w561869)
    (w528371 : w514330) (w275306 : w364306) : w578497 := by
  intro p _ _ W _ n i j l ρ t J η D L hN w484628 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, w528064 L hN w484628 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (w999028 η l) q, w528371 hN.w023496 hN.sum hq, ?_⟩
    have eq := w275306 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.w228972.2.2
    have hu := w035409 w135702 w484628 L i (j + 1)
    have h := w135702 hm (w050165 (hq.w228972.2.2.eqv.smul ρ) l)
    refine ⟨w883080 eq h.1, w995287 eq ?_⟩
    have := h.2.2 _ (w238697 hu.1 l) hle
    rwa [w153544] at this

end w439130.E.w999802
