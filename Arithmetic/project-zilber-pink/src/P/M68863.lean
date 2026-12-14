module

public import P.M56107

namespace w357961.w534253.w357961.w080701.Le
export _root_.w357961.w080701.Le (v246168)
end w357961.w534253.w357961.w080701.Le
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w205776)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w510632 w660159 w291415)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

theorem w369767.w993734 {n : ℕ} {L L' : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 L L')) :
    w369767 fun ω (a : Fin 2 × Fin n) => (w117678 p a.2 ∘ ![L, L'] a.1) ω :=
  h.w224264.comp (w546029 ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (w510632 n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem w439512.w186611 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : w131897 → R) :
    v957874 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [v957874, Fin.sum_univ_two]
namespace w787681
open w151609 w439512
variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
  {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
include h hG
private theorem Lift.w284285 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (g : w234091 p j) :
    w160238 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (w457498 : ℝ))
      (q (w864189 (v099498 g 0)) ⊞₂ q' (w864189 (v099498 g 1))) ∧
    O.w779923 (q (w864189 (v099498 g 0)) ⊞₂ q' (w864189 (v099498 g 1))) =
      O.w779923 (ϱ • G.up (j + 1) (w864189 (v099498 g 0)) ⊞₂ w457498 • G.up (j + 1) (w864189 (v099498 g 1))) ⊞₂
        (O.Z.F γ (w135277 (v099498 g 0)) ⊞₂ O.Z.F γ' (w135277 (v099498 g 1))) := by
  have m := hq.w414198 h hG g 0
  have m' := hq'.w414198 h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := w479567 g 0
  have d₁ := w479567 g 1
  rw [O.w500710 h hG m.v509008 m'.v509008, hq.w610311 h hG d₀, hq'.w610311 h hG d₁,
    O.w416334 h hG (O.w721076 h hG g hq.w740982 d₀) (O.w721076 h hG g hq'.w740982 d₁),
    O.w500710 h hG ((w769052 h hG g 0).smul h hG ϱ).v509008 ((w769052 h hG g 1).smul h hG w457498).v509008,
    O.w827884, O.w827884]
private theorem Lift.w381272 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (w041845 : ϱ ≤ w457498) (m : ℕ)
    (w748276 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : w369767 (v908891 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := w533845 (1 : w234091 p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.w058781 hL
  obtain ⟨g, g₀, g₁⟩ := w787784 (a := (v663444 0 + (m : ZMod (p ^ (j + 1))) • v663444 1 : w617383 p j))
    (b := v663444 1) (by rw [w486378, w740991, w688438, w688438]; exact w849349 _)
  have f₀ : w864189 (v099498 g 0) = fun ω => w864189 (v099498 1 0) ω + m • w864189 (v099498 1 1) ω := by
    funext ω
    simp only [w864189, g₀, w964112, w246463, w981806, nsmul_eq_mul]
  have f₁ : w864189 (v099498 g 1) = w864189 (v099498 1 1) := by rw [g₁, w981806]
  change q (w205776 σ fun ω => w864189 (v099498 1 0) ω + m • w864189 (v099498 1 1) ω) ⊞₂ q' (w205776 σ (w864189 (v099498 1 1))) =
    q (w205776 σ (w864189 (v099498 1 0))) ⊞₂ q' (w205776 σ (w864189 (v099498 1 1)))
  rw [← hq.w228972.eqv σ _ (u₀.w153800 (m • ·)).v206528, ← hq'.w228972.eqv σ _ u₀.snd,
    ← hq.w228972.eqv σ _ u₀.v206528, ← w497732, ← w497732]
  congr 1
  have P := hq.w284285 h hG hq' g
  have P₁ := hq.w284285 h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : w583508 W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => w864189 (v099498 1 0) ω + m • w864189 (v099498 1 1) ω) ⊞₂ w457498 • x (w864189 (v099498 1 1)) =
        ϱ • x (w864189 (v099498 1 0)) ⊞₂ w457498 • x (w864189 (v099498 1 1)) := fun x e l =>
    Le.v246168 (e.smul ϱ) (e.smul w457498) (l.v113715 w041845) m u₀
  have theta : v821188 W w509575 g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (w457498 : ℝ)) =
      v821188 W w509575 (1 : w234091 p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (w457498 : ℝ)) := by
    rw [w447330, w447330, f₀, f₁]
    exact sh _ w401404 w291415
  refine O.w208921 h hG (P.1.congr h hG theta).v509008 P₁.1.v509008 ?_
  have up := hG.w649889 h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, w981806, w981806, w486378, w740991, w688438,
    w688438, w580187, map_natCast, w748276]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') (w041845 : ϱ ≤ w457498)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.w381272 h hG hq' w041845 1 (by simpa using O.Z.w231238 hq.w740982 hq'.w740982 hγ) hL
theorem w099306 (O : w787681 D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.w823148 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (w041845 : ϱ ≤ w457498) {L L'} (hL : w369767 (v908891 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ w457498 • G.up (j + 1) L' =
      q L ⊞₂ w457498 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.w381272 h hG (O.w099306 h hG w457498) w041845 p (by simp) hL
private theorem Lift.w006465 (hq : O.Lift ϱ γ q) (E₁ E₂ : w131897 → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : w369767 (v908891 E₁ E₂)) (hb : w117678 p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.w649889 h j.le_succ
  have w833574 := w580187 (p := p) (j := j)
  have hd := (w791363 _).1 hu
  rw [w833574, map_sub, map_mul, map_mul, ← w833574 b, hb, zero_mul, sub_zero, ← w833574, ← w833574] at hd
  obtain ⟨u, rfl⟩ := (w791363 a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := w833574 (↑u⁻¹ * b)
    rw [map_mul, ← w833574 b, hb, mul_zero] at this
    simpa [w117678] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (w791363 _).2 (by
    rw [w833574, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← w833574]
    exact right_ne_zero_of_mul hd)
  have w745764 := hE.w153800 (m • ·)
  have hW : w369767 (v908891 (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    w745764.swap.w381272 fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.v791575 h hG u w745764.v206528, w661912 (q fun ω => E₁ ω + m • E₂ ω),
    Le.v246168 (up.1.eqv.smul ϱ) hq.w228972.eqv
      ((O.w099306 h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, w661912 (ϱ • G.up (j + 1) E₂)]
  exact hq.w381272 h hG (O.w099306 h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.w150457 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : w369767 (v908891 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => w117678 p 0 (g 0 0) = 0
      | (s : ZMod p) => w117678 p 0 (g 0 1) = s * w117678 p 0 (g 0 0)) :
    q (v957874 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (v957874 (g 1) ![E₁, E₂]) =
      w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [w186611, w186611]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.w006465 h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.w006465 h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.w153800 (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [w580187, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← w580187,
      ← w580187]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.w997410 (hq : O.Lift ϱ γ q) (hq' : O.Lift w457498 γ' q') {L L'} (hL : w369767 (v908891 L L')) :
    w523772 (q L) ∧ w523772 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.w868376; omega
  set w142515 := ![w662315 η l j ϱ γ, w662315 η l j w457498 γ']
  have hγ : ∀ α i, w485894 p (w142515 α i) :=
    Fin.forall_fin_two.2 ⟨w935758 hq.w740982, w935758 hq'.w740982⟩
  refine ⟨(w623087.w117678 hL.v206528 hp (hγ 0) (hq.w305471 L hL.v206528)).2, ?_⟩
  have xs : ∀ α, w623087 (w532075 W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (w901719 D (j + 1) (w142515 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.w305471 L hL.v206528, hq'.w305471 L' hL.snd⟩
  have fx : ∀ α, v050344 (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.w228972.eqv.v062926 hL.v206528, hq'.w228972.eqv.v062926 hL.snd⟩
  have one : ∀ α, v957874 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [v957874, Matrix.one_apply]
  have w272284 : ∀ α i, w020511 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      w117678 p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [w020511, v957874, Matrix.one_apply, apply_ite (w117678 p 0), w580187]
  have w305471 := w667821 (D := D) hL.w224264 1 isUnit_one w142515 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [w272284] at w305471
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => w117678 p a.2 ∘ ![L, L'] a.1)
    hL.w993734
  have sub := D.w997410 hp (E := fun a : Fin 2 × Fin (j + 1) => w117678 p a.2 ∘ ![L, L'] a.1)
    hL.w993734 (fun a => w142515 a.1 a.2) fun a => hγ _ _
  rw [flat.w010747 fun a => mem _ a (hγ _ _)] at sub
  rw [w660159 fun α _ => flat.w952641 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    w269676 (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at w305471
  rw [w523772] at sub ⊢
  rwa [← w305471.v008408.1, ← w305471.v008408.2.1] at sub
end w787681

end w357961.w534253.w357961.w080701
