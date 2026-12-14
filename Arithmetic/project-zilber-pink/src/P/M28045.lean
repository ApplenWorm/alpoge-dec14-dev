import P.M15935
import P.M55910
import P.M84468
import P.M98250
import P.M56106

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem w163321 (l : w326116) (𝔥 : Lie (g + r)) : v482476 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem w199134 (l : w326116) (L : w779333 g M) {𝔥 : Lie (g + r)} {T} (a : w668408 𝔥 T) {W} (h : W ⊆ w059429 (w457624 g r M) (v460018 𝔥 T)) :
    w309973 M W + w293545 M W ≤ w457948 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, w014075 M S ∧ W ⊆ S ∧ w293545 M S = n}) ⟨_, ⟨𝔥, T, a, w163321 l 𝔥, rfl⟩, h, (L.w573453 r 𝔥 T a).2.1⟩
  simp only [F.w316019, sub_add_cancel]
  exact_mod_cast this
theorem w788870 (G : w486896) (l : w326116) (L : w779333 g M) {W : Set (w300491 (g + r))} (s : W ⊆ w982834 g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ w309973 M W + w293545 M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.w556812 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, w014075 M S ∧ W ⊆ S ∧ w293545 M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, w163321 l 𝔭, rfl⟩, fun y hy => w884074 _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := w648601 G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (w120770 G l (w822929 l hγ) c).2.2 y hy.1
  have m := w177861 ((t1 (a.w784722.1 hy)).w731507 l) (v089970 γ.1 y)
  rw [t2, a.w796677 l (a.w784722.1 hy), ← (L.w573453 r 𝔥 T a).2.1, e] at m
  simp only [F.w316019, sub_add_cancel]
  exact_mod_cast m
theorem w238639 (l : w326116) (L : w779333 g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : w496948 𝔩 τ₀) {V} (h : V ⊆ w059429 (w457624 g r M) (v460018 𝔩 τ₀))
    (hq : q ∈ v460018 𝔩 τ₀) : w309973 M V + w293545 M V + w457948 (𝔩 ⊓ v804134 q) q ≤ w457948 𝔩 τ₀ + sd q := by
  obtain ⟨x1, w838305, w862646⟩ := (l.w077218 g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.w556812 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.w077218 g r 𝔩 q x1).2.2.2.1 _ (a.w831843 l)).2.2.2.2 ((((l.w556812 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := w199134 l L (a.up le_sup_right s1.2.1) (h.trans (w253176 _ (w838305.ge.trans (w208748 le_sup_left q))))
  unfold sd
  omega
theorem w519660 (k : w582045) {w Z : ℕ} {x : w300491 (g + r)} (h : x ∈ w678417 g r M w Z) (x0 : co M x ≠ 0) : v857391 F.w340002 (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.w340002 _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, w085608, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine w085608 (map_injective (algebraMap ℤ F.w340002) (algebraMap ℤ F.w340002).injective_int
    ((w056784.A.w754557 hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← w182879, w145791 (f1.map _), w182879, f2, mul_zero]
theorem v834982 (G : w486896) (k : w582045) (b : w920562) (L : w779333 g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.v556251 (w982834 g r) (F.w704162 (co M) F.w340002) (w678417 g r M w Z)) {x} (h : x ∈ w678417 g r M w Z) :
    ∃ W, w348806 M (w678417 g r M w Z) W ∧ x ∈ W ∧ w309973 M W + w293545 M W + v857391 K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, w097175⟩, -⟩ := b.w409611 g r M _ _ L.good
  have no := (G.f.w602140 _ _ _ _ _ w097175).1
  obtain ⟨g1, g2, w731638⟩ := L.gen r K inferInstance x h.1
  have w969539 := w731638 (v714144 M K x) (w930791 _ _ h.1) subset_rfl
  obtain ⟨W, w247127, w187560, w850106⟩ := w099934 (w060384 := w014075 M) (⟨Nat.sSup_mem ⟨0, w228282.K.w745139.w161232 (w228282.v542856.w042137 g1.1)
    (w228282.K.w745139.v643380 g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.v043199 (w982834 g r) (F.w357546 (co M)) (w982834 g r)) _)
    g1 (w540491 (w467120 (w374978 K) c) h)
  have w392929 : w309973 M W ≤ w309973 M (v714144 M K x) := w850106
  obtain ⟨y, w223984, y2⟩ := (G.f.w508321 _ _ _ _ _ w097175).1 W F.w340002 w247127.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have w501625 : w293545 M W ≤ w293545 M (v714144 M F.w340002 y) := (G.f.w398042 _ _ _ no).2.2.2.1 _ _ y2
  have w822701 := (L.gen r F.w340002 inferInstance y (w247127.2.1 w223984).1).2.1
  have w372155 := w519660 k (w247127.2.1 w223984) (w097175.ne _ (w247127.2.1 w223984).1)
  exact ⟨W, w247127, w187560 (w930791 _ _ h.1), by omega⟩
def w669737 {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem w221636 {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : v499387 D Φ) :
    (∀ u, v499387 D fun y => Φ (w669737 y u)) ∧ ∀ y, v499387 D fun u => Φ (w669737 y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.v121055 fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [w669737]
  · convert h.v121055 fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [w669737]
theorem w122466 {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : w669737 (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [w669737]
theorem v499387.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : v499387 d f) (l : d ≤ d') : v499387 d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem w703694.mono {R R' : ℕ} (h : w703694 g r M R) (l : R ≤ R') : w703694 g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem n746359 {R μ j v n e M : ℕ} (b : w299695.w524132 R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (w911673 : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨w938564 b (Le.mul Le.v952775 (Le.pow (Le.v570375 w911673) Le.v952775)), w938564 b (Le.add (Le.add (Le.add (Le.v570375 h1)
    (Le.mul (Le.v570375 h2) (Le.v570375 h3))) Le.v952775) (Le.mul (Le.v570375 h2) (Le.v570375 h4))),
    w938564 b (Le.pow (Le.add (Le.v570375 h5) Le.v952775) (Le.add (Le.v570375 h3) Le.v952775)),
    w938564 b (Le.add Le.v952775 (Le.mul (Le.add (Le.v570375 h3) Le.v952775) (Le.v570375 h5))), w938564 b (Le.add Le.v952775 (Le.v570375 h2))⟩
theorem w523663 {R n : ℕ} (b : w299695.w524132 R) (h : n ≤ R) : (R + 2) ^ w056784.A.w219224 n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨w938564 b (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.mul (Le.pow Le.v952775 (Le.mul (Le.add (Le.v570375 h) Le.v952775)
    (Le.add (Le.v570375 h) Le.v952775))) (Le.pow (Le.add (Le.v570375 h) Le.v952775) Le.v952775))), w938564 b (Le.add (Le.v570375 le_rfl) Le.v952775),
    w938564 b (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.v570375 h))⟩
theorem w912468 {R j v n : ℕ} (b : w299695.w524132 R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨w938564 b (Le.add (Le.add (Le.mul (Le.v570375 le_rfl) (Le.v570375 le_rfl)) (Le.mul (Le.v570375 le_rfl) (Le.v570375 le_rfl)))
    (Le.mul (Le.v570375 h2) (Le.v570375 h3))), w938564 b (Le.add (Le.mul (Le.v570375 h2) (Le.v570375 h4)) Le.v952775),
    w938564 b (Le.mul (Le.add (Le.v570375 h2) Le.v952775) (Le.v570375 le_rfl))⟩
theorem w354734 {Z R c n e : ℕ} (b : w299695.w524132 Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  w938564 b (Le.add (Le.mul Le.v952775 (Le.add (Le.mul (Le.v570375 h3) (Le.v570375 h4)) (Le.mul (Le.v570375 h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.v952775 (Le.v570375 le_rfl)) (Le.pow Le.v952775 (Le.v570375 le_rfl))) Le.v952775)
    (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.v570375 h1))) (Le.v570375 le_rfl))))) Le.v952775)
end w228282.w018871
