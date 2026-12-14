module
public import P.M63183
public import P.M12240
public import P.M20424
import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655 w052406

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (w473844 : w870827 G θ ρ μ qs e z o B m₀)

private theorem w928271 {G : ℕ → ℕ} (hint : v074912.Integral G) (E : w198150)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.w889322 g c)
    (ha : E.w889322 g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (w029106 : f ≠ 0)
    (w557112 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (w257099 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (w240261 : w854558 g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', w854558 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (w045771 hint E g c a hc ha hcard D hK w s f hw hs hs0 w029106 w557112
    (fun J => ?_) w240261 hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert w257099 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def w870827.w341513 : Unit → w473844.Z.K := fun _ => w473844.w w421540.v384309

open Classical in
def w870827.w548613 (ω : w352902 ρ) (b : B) (f₀ : w473844.Z.K) :
    Fin (r + 1) ⊕ (w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b) →
      w473844.Z.K :=
  Sum.elim (fun l => w473844.w (w421540.v687809 l b)) fun f => f / f₀

theorem w870827.w045529 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k w473844.Z.K c ∈ gen w473844.w341513 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k w473844.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k w473844.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range w473844.w341513 = {algebraMap k w473844.Z.K θ} := by
    ext
    simp [w870827.w341513, w473844.w465335, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem w870827.w785329 {a : w473844.Z.K} (ha : a ∈ gen w473844.w341513) :
    ∃ c : k, algebraMap k w473844.Z.K c = a := by
  have hle : gen w473844.w341513 ≤ (algebraMap k w473844.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [w870827.w341513, w473844.w465335]⟩
  exact hle ha

theorem w870827.w188066 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : w352902 ρ) (b : B)
    (f₀ : w473844.Z.K) {x : w473844.Z.K} (hx : x ∈ w473844.Z.w667821 b) :
    x ∈ Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : w473844.w (w421540.v687809 l b) = w473844.Z.ξ l / w473844.Z.ξ b := by
      rw [eq_div_iff (w473844.w924029 b), w473844.w197162]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [w870827.w548613, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, w473844.w045529 hθ c⟩ : gen w473844.w341513)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w870827.w096089 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : w352902 ρ)
    (b : B) (f₀ : w473844.Z.K) {v : Fin w473844.Z.n → w473844.Z.K} (w573381 : v ∈ w473844.Z.v110816 b) :
    v ∈ Submodule.span (Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀)),
        y = fun i => w473844.Z.D i u} := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, w473844.w188066 hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, w473844.w188066 hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀))) hx

open Classical in
theorem w870827.w613720 (hG : w767388 G) (hr : r + 1 ≤ w473844.m) {ω : w352902 ρ}
    (w695476 : ω.g ≤ w473844.m) (t : w473844.Z.K) (b : Fin (r + 1)) :
    (w473844.Z.w360413 (w577855 w473844.Z ω) t e b).card ≤ G^[3] w473844.m := by
  have hn : w473844.Z.n ≤ w473844.m := (Nat.le_succ_of_le w473844.w804391).trans hr
  have h1 : ω.g ^ w473844.Z.n ≤ G^[1] w473844.m := hG.v049081 (i := 0) w695476 hn
  have h2 : ω.g ^ w473844.Z.n * w473844.Z.n ≤ G^[2] w473844.m := hG.v904578 h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.v707039 (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem w870827.w931824 (hG : w767388 G) (hr : r + 1 ≤ w473844.m) :
    w473844.w328027.w889322 (G^[5] w473844.m) w473844.w341513 :=
  ⟨(Nat.le_succ_of_le w473844.w293364).trans (hr.trans (hG.w016201 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.w016201 5 _))),
    fun _ => w854558.mono (hG.w324033 (i := 1) (by norm_num) le_rfl) (w473844.size _)⟩

open Classical in
theorem w870827.w100401 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    {ω : w352902 ρ} {g : ℕ} (hg : g ≤ G w473844.m) (w695476 : ω.g ≤ w473844.m)
    (hc : ∀ a b l, ∃ q, v992012 g q ∧ w809924 θ q = ω.c a b l)
    (hs : (w809924 θ qs).IsHomogeneous e) (w240261 : aeval z (w809924 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : w473844.Z.K}
    (hf₀ : f₀ ∈ w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b)
    (w029106 : f₀ ≠ 0) :
    w473844.w328027.w889322 (G^[5] w473844.m) (w473844.w548613 ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b)) + 1 ≤
        G^[5] w473844.m := by
  have w428469 : 1 ≤ G^[4] w473844.m := le_trans (by omega) (hr.trans (hG.w016201 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b)) + 1 ≤
      G^[5] w473844.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := w473844.w613720 hG hr w695476 (aeval w473844.Z.ξ (w809924 θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] w473844.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : w473844.m + 1 ≤ w473844.m + 2).trans
        ((hG.w188650 _).trans (hG.w324033 (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.v707039 h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.w324033 (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le w473844.w293364).trans (hr.trans (hG.w016201 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact w854558.mono (hG.w324033 (i := 1) (by norm_num) le_rfl) (w473844.size _)
  · exact w872400 w947525 _ w428469 (w473844.w312301 hG w947525 hr hg hc hs w240261 hB b hf)
      (w473844.w312301 hG w947525 hr hg hc hs w240261 hB b hf₀) w029106

open Classical in
theorem w870827.w815554 (hG : w767388 G) (w947525 : v074912.v602443 G) (hr : r + 1 ≤ w473844.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : w352902 ρ} {g : ℕ} (hg : g ≤ G w473844.m)
    (w695476 : ω.g ≤ w473844.m) (hc : ∀ a b l, ∃ q, v992012 g q ∧ w809924 θ q = ω.c a b l)
    (hs : (w809924 θ qs).IsHomogeneous e) (w240261 : aeval z (w809924 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : w473844.Z.K}
    (hf₀ : f₀ ∈ w473844.Z.w360413 (w577855 w473844.Z ω) (aeval w473844.Z.ξ (w809924 θ qs)) e b)
    (w029106 : f₀ ≠ 0) (I : Fin w473844.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀)))
      ((w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀) ^ (G^[6] w473844.m) / w473844.w (w421540.v589447 b)) := by
  set A := Algebra.adjoin (gen w473844.w341513) (Set.range (w473844.w548613 ω b f₀))
  set s := w473844.w (w421540.v589447 b)
  set t := aeval w473844.Z.ξ (w809924 θ qs)
  have hs0 : s ≠ 0 := w473844.w607643 hs w240261 hB b
  have hsub : ∀ f ∈ w473844.Z.w360413 (w577855 w473844.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have w346771 : ∀ I, w473844.Z.v015178 (w577855 w473844.Z ω) I ∈ w473844.Z.w360413 (w577855 w473844.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] w473844.m, IsIntegral A ((w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] w473844.m = (G^[6] w473844.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (w346771 I)⟩)).pow _).mul hint
  by_cases hn : w473844.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (w473844.Z.w566536 hn _).isIntegral.tower_top⟩
  have w390114 : w473844.m ≤ G^[5] w473844.m := hG.w016201 5 _
  have w428469 : 1 ≤ G^[4] w473844.m := le_trans (by omega) (hr.trans (hG.w016201 4 _))
  have hsize := fun {f} (hf : f ∈ w473844.Z.w360413 (w577855 w473844.Z ω) t e b) =>
    w473844.w312301 hG w947525 hr hg hc hs w240261 hB b hf
  obtain ⟨w573623, hcard⟩ := w473844.w100401 hG w947525 hr hg w695476 hc hs w240261 hB b hf₀ w029106
  have w054683 := w473844.w931824 hG hr
  have hK : ∀ x : w473844.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := w473844.Z.w628086 b (w473844.w924029 b) x
    exact ⟨p, w473844.w188066 hθ ω b f₀ hp, q, w473844.w188066 hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, w577855 w473844.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => w473844.Z.D i u} :=
    fun j => w473844.w096089 hθ ω b f₀
      ((w655028 k r ι ρ deg hρ ω w473844.Z w473844.eqns).1 j b (w473844.w924029 b))
  have hsA : s ∈ A := by
    have h := w473844.Z.w137723 _ hs b (w473844.w924029 b)
    rw [← w473844.w294728 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (w473844.w924029 b))] at h
    exact w473844.w188066 hθ ω b f₀ h.2
  have w257099 : ∀ (J : Fin w473844.Z.n → Fin ω.g) (i₀ : Fin w473844.Z.n),
      (Matrix.updateRow (Matrix.of fun i => w577855 w473844.Z ω (J i)) i₀
        fun i => w473844.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => w473844.Z.D i s / s) = w473844.Z.w367199 t e b :=
      funext fun i => (w473844.w326736 b i).symm
    have hm : w473844.Z.w958292 (w577855 w473844.Z ω) (w473844.Z.w367199 t e b) J i₀ ∈
        w473844.Z.w360413 (w577855 w473844.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have w872695 : w854558 (G^[5] w473844.m) w473844.w328027.y s⁻¹ :=
    w854558.mono (hG.w324033 (i := 2) (j := 5) (by norm_num) le_rfl)
      (w947525.w496484.v308409 (w473844.size _))
  have hyz : ∀ I, w854558 (G^[5] w473844.m) w473844.w328027.y (w473844.Z.v015178 (w577855 w473844.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : w473844.Z.v015178 (w577855 w473844.Z ω) I = 0
    · rw [h0, div_zero]
      exact w854558.mono (le_trans (by omega : 2 ≤ w473844.m + 2) ((hG.w188650 _).trans
        (hG.w324033 (i := 1) (j := 5) (by norm_num) le_rfl)))
        (w615794 _ (Or.inl rfl))
    · exact w872400 w947525 _ w428469 (hsize hf₀) (hsize (w346771 I)) h0
  obtain ⟨N, hN, hint⟩ := w928271 w947525.v950772 w473844.w328027
    (G^[5] w473844.m) w473844.w341513 (w473844.w548613 ω b f₀) w054683 w573623 hcard (Nat.pos_of_ne_zero hn)
    w473844.Z.D hK (w577855 w473844.Z ω) s f₀ hw hsA hs0 w029106 (fun I => hsub _ (w346771 I)) w257099 w872695
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end w618655

end w387988.w607049
