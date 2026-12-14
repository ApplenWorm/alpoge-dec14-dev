module

public import P.M48326

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

theorem w369767.w993734 {n : ℕ} {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w369767 fun ω (a : Fin 2 × Fin n) => (w117678 p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => w117678 p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (w510632 n).comp_left
  exact h.w224264.comp (w546029 (Equiv.ofBijective _ bij))
theorem w439512.w186611 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : w131897 → R) :
    v957874 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [v957874]

namespace w787681
open w151609 w439512
variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
  {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
include h hG
private theorem Lift.w284285 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (g : w234091 p j) :
    w160238 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (w457498 : ℝ)) (q (w864189 (v099498 g 0)) ⊞₂ q' (w864189 (v099498 g 1))) ∧
    O.w779923 (q (w864189 (v099498 g 0)) ⊞₂ q' (w864189 (v099498 g 1))) =
      O.w779923 (ϱ • G.up (j + 1) (w864189 (v099498 g 0)) ⊞₂ w457498 • G.up (j + 1) (w864189 (v099498 g 1))) ⊞₂
        (O.Z.F γ (w135277 (v099498 g 0)) ⊞₂ O.Z.F γ' (w135277 (v099498 g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (w864189 (v099498 g i)) ∈ w996485 G g := fun c i => ((w769052 h hG g i).smul h hG c).v509008
  refine ⟨(hq.w414198 h hG g 0).box h hG (hq'.w414198 h hG g 1), ?_⟩
  rw [O.w500710 h hG (hq.w414198 h hG g 0).v509008 (hq'.w414198 h hG g 1).v509008, hq.w610311 h hG (w479567 g 0),
    hq'.w610311 h hG (w479567 g 1), O.w500710 h hG (mem ϱ 0) (mem w457498 1), O.w827884, O.w827884,
    O.w416334 h hG (O.w721076 h hG g hq.w740982 (w479567 g 0)) (O.w721076 h hG g hq'.w740982 (w479567 g 1))]
private theorem Lift.w381272 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (w041845 : ϱ ≤ w457498) (m : ℕ)
    (w748276 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : w369767 (v908891 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := w533845 (1 : w234091 p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.w058781 hL
  rw [← hq.w228972.eqv σ _ h₀.v206528, ← hq'.w228972.eqv σ _ h₀.snd, ← w497732]
  refine (congrArg (· ⊞₂ _) (hq.w228972.eqv σ _ (h₀.w153800 (m • ·)).v206528).symm).trans
    ((w497732 _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have w199037 : w135277 (v663444 0 + (m : ZMod (p ^ (j + 1))) • v663444 1 : w617383 p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [w486378, w740991, w688438, w688438, w580187, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := w787784 (a := v663444 0 + (m : ZMod (p ^ (j + 1))) • v663444 1) (b := (v663444 1 : w617383 p j))
    (by rw [w199037, w688438]; exact w849349 _)
  have w037275 : w864189 (v099498 g 0) = fun ω => w864189 (v099498 1 0) ω + m • w864189 (v099498 1 1) ω := by
    simp only [g₀, w864189, w964112, w246463, nsmul_eq_mul]
    rfl
  have w456118 : w864189 (v099498 g 1) = w864189 (v099498 1 1) := congrArg w864189 g₁
  have flat : ∀ {x : w583508 W (j + 1)}, Eqv x → Le x x →
      ϱ • x (w864189 (v099498 g 0)) ⊞₂ w457498 • x (w864189 (v099498 g 1)) = ϱ • x (w864189 (v099498 1 0)) ⊞₂ w457498 • x (w864189 (v099498 1 1)) := fun hx le => by
    rw [w037275, w456118]
    exact (le.v113715 w041845).v246168 (hx.smul ϱ) (hx.smul w457498) m h₀
  obtain ⟨w414198, w779923⟩ := hq.w284285 h hG hq' g
  obtain ⟨w493007, w481585⟩ := hq.w284285 h hG hq' 1
  have up := hG.w649889 h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, w199037, w688438, w748276, ← w688438 (j := j), ← w688438 (j := j), ← g₀] at w779923
  rw [← w037275]
  rw [g₁] at w414198
  exact O.w208921 h hG (w414198.congr h hG (by rw [w447330, w447330, flat w401404 w291415])).v509008 w493007.v509008
    (w779923.trans w481585.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (w041845 : ϱ ≤ w457498)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.w381272 h hG hq' w041845 1 (by simpa using O.Z.w231238 hq.w740982 hq'.w740982 hγ) hE
theorem w099306 (O : w787681 D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.w823148 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (w041845 : ϱ ≤ w457498) {L L'} (hL : w369767 (v908891 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ w457498 • G.up (j + 1) L' = q L ⊞₂ w457498 • G.up (j + 1) L' := by
  simpa using hq.w381272 h hG (O.w099306 h hG w457498) w041845 p (by simp) hL
private theorem Lift.w351189 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : w369767 (v908891 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : w117678 p 0 (g 0 1) = 0) :
    q (v957874 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (v957874 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.w099306 h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, v957874 (c • a) ![E₁, E₂] = fun ω => c * v957874 a ![E₁, E₂] ω := fun c a => by
    simp [w186611, mul_add, mul_assoc]
  have add : ∀ a b, v957874 (a + b) ![E₁, E₂] = fun ω => v957874 a ![E₁, E₂] ω + v957874 b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [w186611, Pi.add_apply]
    ring
  refine (w922614 {0} (fun g => w369767 (v908891 (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])) ∧
    q (v957874 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (v957874 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [w186611] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.w381272 fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.w381272 fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.v791575 h hG β u.v206528, e]
    · rw [← e]
      exact congrArg _ (hy.v791575 h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.w153800 id).swap, ?_⟩
    rw [← e, w661912, w661912 (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.w153800 (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.w153800 (p * ·)).swap, ?_⟩
      rw [← e, w661912, w661912 (q _)]
      simpa using le.v246168 hy.w228972.eqv hq.w228972.eqv p u.swap
theorem Lift.w150457 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : w369767 (v908891 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => w117678 p 0 (g 0 0) = 0
      | (s : ZMod p) => w117678 p 0 (g 0 1) = s * w117678 p 0 (g 0 0)) :
    q (v957874 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (v957874 (g 1) ![E₁, E₂]) =
      w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ w117678 p 0 (g' 0 1) = 0 ∧
      ∀ i, v957874 (g i) ![E₁, E₂] = v957874 (g' i) ![w339665 E₁ E₂ s, w734374 E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.w351189 h hG (w418397 hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [w186611, w339665, w734374, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change w117678 p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [w580187] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [w186611, w339665, w734374]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.w997410 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L L'} (hL : w369767 (v908891 L L')) :
    w523772 (q L) ∧ w523772 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.w868376; omega
  refine ⟨(w623087.w117678 hL.v206528 hp (w935758 hq.w740982) (hq.w305471 L hL.v206528)).2, ?_⟩
  have one : ∀ α, v957874 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, w186611]
  have digit : ∀ α i, w020511 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      w117678 p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, w020511, v957874, w580187, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![w662315 η l j ϱ γ, w662315 η l j w457498 γ']
  have w740982 : ∀ α i, w485894 p (c α i) := Fin.forall_fin_two.2 ⟨w935758 hq.w740982, w935758 hq'.w740982⟩
  have w305471 := w667821 (D := D) hL.w224264 1 isUnit_one c w740982 ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.w228972.eqv.v062926 hL.v206528, hq'.w228972.eqv.v062926 hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.w305471 L hL.v206528, hq'.w305471 L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.w993734
  have tail := D.w997410 hp hL.w993734 (fun a => c a.1 a.2) fun a => w740982 a.1 a.2
  rw [flat.w010747 fun a => mem _ a (w740982 _ _)] at tail
  rw [w269676 zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at w305471
  simp only [digit, fun α => flat.w952641 (w := fun i => D.w173384 (c α i) (w117678 p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (w740982 α i)] at w305471
  obtain ⟨law, norm, -⟩ := w305471.v008408
  change w523772 (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [w523772, law, norm]
  exact tail
end w787681

end w357961.w080701
