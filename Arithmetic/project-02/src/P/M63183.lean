module
public import P.M56819
public import P.M62515
public import P.M35996
public import P.M16151
import P.M19194

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655 w052406

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev w870827.w328027 (w473844 : w870827 G θ ρ μ qs e z o B m₀) : w198150 :=
  ⟨w473844.Z.K, w473844.T, fun t => w473844.w t, w473844.indep⟩

variable (w473844 : w870827 G θ ρ μ qs e z o B m₀)

include w473844 in
theorem w870827.w098373 : z o ≠ 0 := by
  intro h0
  have h1 : w473844.w (w421540.v724479 o) = 1 := by rw [w473844.w341829, w473844.w977249]
  have h := w473844.spec (X (w421540.v724479 o) - 1) (by simp [h1])
  simp [w034303, w553900, w421540.v724479, h0] at h

include w473844 in
theorem w870827.w273537 (hs : (w809924 θ qs).IsHomogeneous e)
    (w240261 : aeval z (w809924 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (w809924 θ qs) ≠ 0 := by
  have h := hs.v526583 (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w473844.w098373)) w240261

theorem w870827.w607643 (hs : (w809924 θ qs).IsHomogeneous e)
    (w240261 : aeval z (w809924 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    w473844.w (w421540.v589447 b) ≠ 0 := by
  intro h0
  have h := w473844.spec (X (w421540.v589447 b)) (by simp [h0])
  simp only [aeval_X, w034303, w553900, w421540.v589447, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact w473844.w273537 hs w240261 h
  · exact h.elim ((hB b).mp b.2) w473844.w098373

theorem w870827.w604487 (w947525 : v074912.v602443 G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : v992012 g q) (hg : g ≤ G w473844.m) :
    w854558 (G^[2] w473844.m) w473844.w328027.y (aeval w473844.Z.ξ (w809924 θ q)) := by
  have w573381 : ∀ o' : Option (Fin (r + 1)),
      w854558 (G w473844.m) w473844.w328027.y (o'.elim (w473844.w w421540.v384309) w473844.Z.ξ) := by
    rintro (_ | l)
    · exact w473844.size _
    · rw [Option.elim_some, ← w473844.w341829]
      exact w473844.size _
  refine (w947525.w129731 w473844.w328027 _ _).1 _ _ w573381
    ⟨q, 1, v992012.mono hg hq, w002415 _, by simp, ?_⟩
  rw [map_one, one_mul, w904455, w473844.w465335]

theorem w870827.w412900 (hG : w767388 G) (hr : r + 1 ≤ w473844.m) (i : Fin w473844.Z.n) :
    w473844.w328027.w889322 (G w473844.m) fun t => w473844.Z.D i (w473844.w328027.y t) := by
  have hm : r + 1 ≤ G w473844.m := hr.trans (hG.v269580 _).le
  have hT : Fintype.card w473844.T ≤ G w473844.m := (Nat.le_succ_of_le w473844.w293364).trans hm
  refine ⟨hT, hT, fun t =>
    w854558.mono ((Nat.le_add_left 2 w473844.m).trans (hG.w188650 _))
      (w615794 _ ?_)⟩
  have h := w473844.dual i (w473844.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change w473844.Z.D i (w473844.w t) = 0 ∨ w473844.Z.D i (w473844.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem w870827.w241470 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    (i : Fin w473844.Z.n) (j : w421540 r B) :
    w854558 (G^[2] w473844.m) w473844.w328027.y (w473844.Z.D i (w473844.w j)) :=
  w947525.v187407 w473844.w328027 _ (w473844.Z.D i) _ (w473844.w412900 hG hr i) (w473844.size j)

theorem w870827.w714526 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    {ω : w352902 ρ} {g : ℕ} (hg : g ≤ G w473844.m)
    (hc : ∀ a b l, ∃ q, v992012 g q ∧ w809924 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin w473844.Z.n) : w854558 (G^[3] w473844.m) w473844.w328027.y (w577855 w473844.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → w473844.Z.K :=
    Sum.elim (fun l => aeval w473844.Z.ξ (ω.c a w473844.Z.o l)) fun l => w473844.Z.D i (w473844.Z.ξ l)
  have hu : ∀ j, w854558 (G^[2] w473844.m) w473844.w328027.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a w473844.Z.o l
      simpa [u, ← hq'] using w473844.w604487 w947525 hq hg
    · simpa [u, ← w473844.w341829] using w473844.w241470 hG w947525 hr i (w421540.v724479 l)
  have hb : r + 1 + 2 ≤ G^[2] w473844.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.w188650 _).trans (hG.w324033 (i := 1) (by norm_num) le_rfl))
  refine (w947525.w129731 w473844.w328027 _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    v992012.mono (by simpa using hb) (w368808 Finset.univ _ _), w002415 _,
    by simp, ?_⟩
  simp [u, w577855, v963597.v489398]

theorem w870827.w326736 (b : B) (j : Fin w473844.Z.n) :
    w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b j =
      w473844.Z.D j (w473844.w (w421540.v589447 b)) / w473844.w (w421540.v589447 b) := by
  have h : aeval w473844.Z.ξ (w809924 θ qs) / w473844.Z.ξ b ^ e = w473844.w (w421540.v589447 b) := by
    rw [← w473844.w294728 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (w473844.w924029 b))]
  simp only [v963597.w367199, h, Pi.smul_apply, smul_eq_mul, v963597.w466165]
  rw [inv_mul_eq_div]

open Classical in
theorem w870827.w312301 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    {ω : w352902 ρ} {g : ℕ} (hg : g ≤ G w473844.m)
    (hc : ∀ a b l, ∃ q, v992012 g q ∧ w809924 θ q = ω.c a b l)
    (hs : (w809924 θ qs).IsHomogeneous e) (w240261 : aeval z (w809924 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : w473844.Z.K}
    (hf : f ∈ w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b) :
    w854558 (G^[4] w473844.m) w473844.w328027.y f := by
  have hW := w473844.w714526 hG w947525 hr hg hc
  have hn : Fintype.card (Fin w473844.Z.n) ≤ G^[3] w473844.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le w473844.w804391).trans (hr.trans (hG.w016201 3 _))
  have h1 : 1 ≤ G^[2] w473844.m := le_trans (by omega) (hr.trans (hG.w016201 2 _))
  have hdl : ∀ j, w854558 (G^[3] w473844.m) w473844.w328027.y
      (w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b j) := by
    intro j
    rw [w473844.w326736 b j]
    exact w872400 w947525 _ h1 (w473844.w241470 hG w947525 hr j _)
      (w854558.mono (hG.w324033 (i := 1) (by norm_num) le_rfl) (w473844.size _))
      (w473844.w607643 hs w240261 hB b)
  rw [v963597.w360413, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (w947525.w129731 _ _ (Fin w473844.Z.n)).2 _ hn fun i j => hW _ _
  · refine (w947525.w129731 _ _ (Fin w473844.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem w870827.w100280 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    {ω : w352902 ρ} {g : ℕ} (hg : g ≤ G w473844.m)
    (hc : ∀ a b l, ∃ q, v992012 g q ∧ w809924 θ q = ω.c a b l)
    (hs : (w809924 θ qs).IsHomogeneous e) (w240261 : aeval z (w809924 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : w473844.Z.K}
    (hf₀ : f₀ ∈ w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b)
    (w029106 : f₀ ≠ 0) (I : Fin w473844.Z.n → Fin ω.g) :
    w854558 (G^[7] w473844.m) w473844.w328027.y
      ((w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀) ^ (G^[6] w473844.m) / w473844.w (w421540.v589447 b)) := by
  have h1 : 1 ≤ G^[4] w473844.m := le_trans (by omega) (hr.trans (hG.w016201 4 _))
  have hs0 := w473844.w607643 hs w240261 hB b
  have hx : w854558 (G^[5] w473844.m) w473844.w328027.y (w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀) :=
    w872400 w947525 _ h1 (w473844.w312301 hG w947525 hr hg hc hs w240261 hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (w473844.w312301 hG w947525 hr hg hc hs w240261 hB b hf₀) w029106
  have w022138 : G^[5] w473844.m ≤ G^[6] w473844.m := hG.w324033 (by norm_num) le_rfl
  have w306891 : G w473844.m ≤ G^[6] w473844.m := hG.w324033 (i := 1) (by norm_num) le_rfl
  refine (w947525.w129731 w473844.w328027 (G^[6] w473844.m) (Fin 2)).1
    ![w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀, w473844.w (w421540.v589447 b)] _
    (fun j => by fin_cases j; exacts [w854558.mono w022138 hx, w854558.mono w306891 (w473844.size _)])
    ⟨X 0 ^ G^[6] w473844.m, X 1, w766518 _ _,
      v992012.mono (h1.trans (hG.w324033 (by norm_num) le_rfl)) (w721313 _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end w618655

end w387988.w607049
