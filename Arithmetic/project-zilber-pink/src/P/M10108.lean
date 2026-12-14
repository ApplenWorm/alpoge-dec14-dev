import P.M99127
import P.M92134
import P.M83926

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix w581521 w581521.L w581521.w234091 w581521.w234091.w544874 w581521.w234091.w236753 w892357 w837530 w837530.w337339
open w399838 (w524132 A w265480 w123946 w224615 w599178 w271790)
open w399838.w060607 (w758391 w511838 w031921)
open w399838.K (w407511 w975141 w294069)
open w810138 (v460876)
open w228282 (w228578)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem w899648 {D : w063846} (h : w224615 D Z) (l : Z ≤ Y) : w224615 D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => w758391 (h.2.2 i) l⟩
theorem w128656 {B : w892357 g} (h : w753068 B Z) (l : Z ≤ Y) : w753068 B Y :=
  ⟨w899648 h.1 l, w899648 h.2.1 l, w899648 h.2.2.1 l, fun i j k => w758391 (h.2.2.2 i j k) l⟩
theorem w849784 {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (w426023 e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [w932835]))
theorem w488736 {n : ℕ} (b : Fin n → v460876 g ℤ) (a : w295602 n ℂ) (p q) : v153280 ℂ b a p q = ∑ i, a i * b i p q := by
  simp [w845736, Matrix.sum_apply]
theorem w617007 {B : w892357 g} {b} (e : B.ρ = v153280 ℚ b) (h : w753068 B Z) (i p q) : w123946 Z (b i p q : ℂ) := by
  have := w399838.K.P.w174985 (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, w875959] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem w314679 {D E : w063846} (ε : Fin D.n → Fin E.n) (z : w524132 Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (w059037 : ∀ x y : w295602 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, w599178 Z α ∧ w271790 E D α 0 ∧ ∀ y, w343542 α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, w343542 α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, w343542, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ w511838 (by simpa using o) o, w031921 o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, w059037]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(v286093.w536226 (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : w892357 g} {B₂ : w892357 (g + g)} {E₂ : w063846} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.w878712.n → v460876 g ℤ} {b' : Fin B'.w878712.n → v460876 g ℤ} {b₂ : Fin B₂.w878712.n → v460876 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem w779333.small (h : w779333 e e₂ b b' b₂ Λ) (ρ : B.ρ = v153280 ℚ b) (ρ' : B'.ρ = v153280 ℚ b') (ρ₂ : B₂.ρ = v153280 ℚ b₂) (s : w753068 B Z) (s' : w753068 B' Z)
    (s₂ : w753068 B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => w837530.w599283 (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := w069986 (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, w123946 Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ w511838 (by simpa using o) o, w031921 o]
  rw [w, w849784, w849784, w849784] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, w123946 (A 5 Z) (w426023 B₂.e t (w426023 e d d') j) := (w849784 _).2 ⟨fun j => w541192 4 1 Z ▸ w333840 ((w975141 z).w774495 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => v153280 ℂ b₂ t p.1 p.2) (fun p i => w758391 (w617007 ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, w371625, reindex_apply, submatrix_apply]
      generalize (w228282.w694113 g g).symm p.1 = p1
      generalize (w228282.w694113 g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(w488736 b a p1 p2).symm.subst (v580090 z s.2.1.2.1.1 q.1.1 fun i => w617007 ρ s i _ _), w031921 (o.trans (l 1)),
        w031921 (o.trans (l 1)), (w488736 b' a' p1 p2).symm.subst (v580090 z s'.2.1.2.1.1 q.2.1 fun i => w617007 ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.w843041 (Matrix.ext fun p p' => (w488736 _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (w488736 _ _ _ _).symm⟩) j,
    (w849784 _).2 ⟨fun j => w758391 (q.1.2 j) (l 5), fun j => w758391 (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((w399838.K.v783589.w085240 _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem w779333.w297890 (h : w779333 e e₂ b b' b₂ Λ) (a₀ : w481439) (x : w037870) (w942729 : w399838.w651187.w349564) (w779923 : w265480 F) (w293067 : w399838.w883958 F) (s₂ : w224615 E₂ Z)
    (s : w224615 B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.w496948 U y) (d : E₂.v699124 U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.v699124 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := w942729 B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (w293067 E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 x.lv x.w599009 t o).1
  obtain ⟨v, w573381⟩ := ((x.w924829 E₂ _ _ o').2.1 N).1 (v286093.w497516 t d)
  have sp : w591806 _ (F (F Z) * N ^ 2) := w006108.w487574 w573381 o' fun i => Submodule.subset_span ⟨(w573381.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (w293067 E₂ _ (w899648 s₂ (w576097 w779923 Z).le)).2.1 _ _ N v q o' w573381 j i⟩
  obtain ⟨N', nb, w807418⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (w475849.v777704 sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (v286093.w680328 _ _).symm, fun i => w475849.w236842 (hA i) v⟩))).1 _
    (h.w779527.w831843 (fun w => by rw [w439373, h.w059037]) (h.w861585 a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.v905798 a₀.G.f.w079153 a₀.G.f.w586532 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := w805401 w779923 (Nat.zero_le 4) Z
    have z : w524132 (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (w837530.w599283 u Z).trans (w283641 w779923 4 Z)
    have : w399838.K.w219439 (w407511 z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : w399838.K.w219439 (w407511 z) N 0 := ⟨n.trans l⟩
    have : w399838.K.w219439 (w407511 z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : w399838.K.w219439 (w407511 z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : w399838.K.w219439 (w407511 z) (F (F Z)) 0 := ⟨w805401 w779923 (m := 2) (by omega) Z⟩
    exact (w294069 z _).trans (((w837530.w599283 (by omega) _).trans (w779923.le _)).trans (w922984 w779923 le_rfl))
  convert v286093.w497516 i w807418 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (w430843 γ⁻¹), show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, one_mulVec]
theorem w836661 (a : w481439) (x : w037870) (w942729 : w399838.w651187.w349564) (w779923 : w265480 F) (w293067 : w399838.w883958 F) (p : w028215 e) (p₂ : w028215 e₂) (s : w753068 B Z) (s' : w753068 B' Z)
    (s₂ : w753068 B₂ Z) (t : w224615 E₂ Z) (G : w508236 E₂.n) : ∃ U : w508236 B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.w496948 G y → E₂.v699124 G N → ∃ N' ≤ F^[5] Z, B₂.E.v699124 U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), w668408 (B := B₂) (𝔥, U) (w228578 x.1 x'.1, v780494 e x.2 x'.2) ↔ v033979 B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := w326895 B.w979631
  obtain ⟨b', ρ', m'⟩ := w326895 B'.w979631
  obtain ⟨b₂, ρ₂, m₂⟩ := w326895 B₂.w979631
  obtain ⟨Λ, h⟩ := w688832 p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.w297890 a x w942729 w779923 w293067 t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, w066881⟩ := (w228282.LT.w605654.w505129 _ _).1 u.1
  refine and_congr ((w105584 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (w105584 B m1) (w105584 B' w066881))).symm))
    (and_congr h.w779527.v121055 ?_)
  rw [h.v687841 a.l m1 w066881, ← w439373]
  exact h.w779527.v509008

end w175273.T
