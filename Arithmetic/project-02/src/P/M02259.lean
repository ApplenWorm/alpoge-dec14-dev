module
public import P.M88690
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835.v861911
open NumberField Height Module MvPolynomial w439130.V.w618655

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : v861911 r p γ K)

def w336478 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev w263514 : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def w193424 (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.w263514 => w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def v124024 (hX : X.v724991 g) (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.v908891 hX w107538).n + 1) → (X.v908891 hX w107538).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev w328027 (hX : X.v724991 g) : w198150 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem w719894 (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem w388451 (hX : X.v724991 g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem w374168 (hX : X.v724991 g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem w199376 (hX : X.v724991 g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem w037179 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : w854558 (G^[i] g) X.v x) : w854558 (G^[j] g) X.v x :=
  w854558.mono (hG.w324033 hij le_rfl) h

private theorem w116749 (hG : w767388 G) (hX : X.v724991 g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    w854558 (G^[k] g) X.v (X.W i) :=
  w037179 hG (Nat.zero_le k) (hX.size i)

private theorem w828935 (hL : v074912.v602443 G) (hX : X.v724991 g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (G^[1] g) X.v (m : K) :=
  (hL.1 (w328027 hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem w615794 (hL : v074912.v602443 G) (hX : X.v724991 g) {x : K} (hx : x = 0 ∨ x = 1) :
    w854558 (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using w828935 hL hX 0 (by simp)
  · simpa using w828935 hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem w087197 (hL : v074912.v602443 G) (hX : X.v724991 g) {k : ℕ} {x y : K}
    (hx : w854558 (G^[k] g) X.v x) (hy : w854558 (G^[k] g) X.v y) :
    w854558 (G^[k + 1] g) X.v (x + y) ∧ w854558 (G^[k + 1] g) X.v (x * y) ∧
      w854558 (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (w328027 hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem w501757 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, w854558 (G^[k] g) X.v (M i j)) : w854558 (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (w328027 hX) _ ι).2 M (hc.trans (hG.w016201 k g)) hM

private theorem w889133 (hL : v074912.v602443 G) (hX : X.v724991 g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, w854558 (G^[k] g) X.v (w l)) (hx : w913216 (G^[k] g) w x) :
    w854558 (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (w328027 hX) _ ι).1 w x hw hx

private theorem w706604 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : w854558 (G^[k] g) X.v x) : w854558 (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.w016201 k g
  have w887369 : (w328027 hX).w889322 (G^[k] g) fun a => D ((w328027 hX).y a) :=
    ⟨(w388451 hX).trans hg, (w388451 hX).trans hg,
      fun a => w037179 hG hk (w615794 hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (w328027 hX) _ D x w887369 hx

private theorem w322859 (hX : X.v724991 g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.v932159 t') = 0 ∨ X.D t (X.v932159 t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem w658285 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538)
    (a c : X.U ⊕ X.T) : w107538 a (X.v c) = 0 ∨ w107538 a (X.v c) = 1 := by
  rcases a with j | t
  · rw [w197245.1 j c]
    split_ifs <;> simp
  · rw [w197245.2 t]
    exact w322859 hX t c

private theorem w004972 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (b l : Fin (r + 1)) :
    w854558 (G^[2] g) X.v (X.v455516 b l) := by
  have hb : w854558 (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (w087197 hL hX (w116749 hG hX 0 (.inr b)) (w116749 hG hX 0 (.inr b))).2.2
  rw [v455516, div_eq_mul_inv]
  exact (w087197 hL hX (w116749 hG hX 1 (.inr l)) hb).2.1

private theorem w460405 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : w854558 (G^[3] g) X.v (X.w185648 b ε l) := by
  have h1 : w854558 (G^[2] g) X.v 1 :=
    w037179 hG (show 1 ≤ 2 by norm_num) (w615794 hL hX (Or.inr rfl))
  unfold w185648
  split_ifs
  · exact (w087197 hL hX h1 (w004972 hG hL hX b l)).1
  · exact w037179 hG (show 2 ≤ 3 by norm_num) (w004972 hG hL hX b l)

private theorem w832571 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    w854558 (G^[3] g) X.v (X.v761929 b ε φ a) := by
  rcases a with j | t
  · exact w116749 hG hX 3 _
  · exact w460405 hG hL hX b ε _

private theorem w943701 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g)
    {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    w854558 (G^[6] g) X.v (w439130.V.w693344 (fun a => w107538 a) (X.v761929 b ε φ)) := by
  have w023342 : ∀ a i, w854558 (G^[5] g) X.v (w107538 a (X.v761929 b ε φ i) / X.v761929 b ε φ i) := by
    intro a i
    have hu := w832571 hG hL hX b ε φ i
    have hd := w706604 hG hL hX (w107538 a) (w658285 hX w197245 a) (show 1 ≤ 3 by norm_num) hu
    have hi := (w087197 hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (w087197 hL hX hd hi).2.1
  unfold w439130.V.w693344
  exact w501757 hG hL hX _ (w388451 hX) fun a i => w023342 a i

private theorem w370406 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (i : Fin p) (t : X.T) :
    w854558 (G^[3] g) X.v (X.v204373 i t) := by
  have hD : ∀ l, w854558 (G^[2] g) X.v (X.D t (X.v932159 l)) := fun l =>
    w706604 hG hL hX (X.D t) (w322859 hX t) le_rfl (w116749 hG hX 1 (.inr l))
  refine w889133 (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.v932159 l)) ?_ ?_
  · rintro (j | l)
    · exact w116749 hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, w002415 _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), v992012 (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (w721313 _)
    refine (v992012.v078602 _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.v707039 (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.w016201 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.v707039 (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [v204373, aeval_rename, map_sum]

private theorem w336113 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) (s : Option X.T) :
    w854558 (G^[4] g) X.v (X.f s) :=
  w501757 hG hL hX _ (w374168 hX) fun t t' => w370406 hG hL hX _ _

private theorem w592000 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : w854558 (G^[1] g) X.v (X.v812463 b) := by
  induction b using Fin.cases with
  | zero => exact w615794 hL hX (Or.inr (by simp [w870462.w335607]))
  | succ b =>
    show w854558 _ _ (w870462.w335607 X.W b.succ)
    rw [w870462.w335607, Fin.cons_succ]
    unfold w870462.v958394
    split_ifs
    · exact w615794 hL hX (Or.inr rfl)
    · exact w116749 hG hX 1 _

private theorem w042227 (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : w854558 (G^[k] g) X.v x) : w913216 (G^[k + 1] g) X.v812463 x := by
  have hlt : g < G^[1] g := hG.v269580 g
  have w510383 : G^[1] g ≤ G^[k] g := hG.w324033 hk le_rfl
  have w887369 : (w328027 hX).w889322 (G^[k] g) X.v812463 :=
    ⟨(w388451 hX).trans (hG.w016201 k g), by have := w199376 hX; simp only [Fintype.card_fin]; omega,
      fun b => w037179 hG hk (w592000 hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.v812463) = ⊤ :=
    (w870462.w938025 X.W).trans hX.w553629
  have hmem : x ∈ gen X.v812463 := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.v812463)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (w328027 hX) _ _ X.v812463 x w887369 hx hmem

private theorem w595514 (hX : X.v724991 g) (a : X.U ⊕ X.T) : X.v812463 (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [w719894] at h0 ⊢
  simp [index, w870462.w335607, w870462.v958394, h0]

private theorem w823860 {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : w854558 m y x) : w854558 m (y ∘ e.symm) x := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem w232558 (hG : w767388 G) (hX : X.v724991 g) : Fintype.card X.w263514 ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.v049081 (i := 0) le_rfl le_rfl
  have w462571 : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.w089393 (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have w728137 : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.v904578 htwo w462571
  have w367731 : r + 1 ≤ G^[2] g := hr.trans (hG.w016201 2 g)
  have hc : Fintype.card X.w263514 = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [w263514, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.v904578 w367731 w728137

private theorem w000658 {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have w915672 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have w905775 := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have w485701 := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 w485701
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) (hX : X.v724991 g)
  {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538)
include hG hL hX w197245

theorem w560547 : Field.w133511 (w336478 G g) X.v (X.w193424 w107538) := by
  have w560937 : ∀ {k}, k ≤ 40 → G^[k] g ≤ w336478 G g := fun hk => hG.w324033 hk le_rfl
  refine And.intro ?_ fun x hx => w854558.mono (w560937 (show 6 ≤ 40 by norm_num)) ?_
  · have hF := w232558 hG hX
    have hV := w199376 hX
    have hT := w374168 hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.v269580 g; have := hG.w324033 (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.w397981 g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.v904578 h5 le_rfl
    have hc : (X.w193424 w107538).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.w263514 + Fintype.card (Option X.T) + 1 := w000658 X.W (fun i => (X.W i)⁻¹)
      (fun β : X.w263514 => w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (w560937 (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [w193424, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact w116749 hG hX 6 i
    · exact w037179 hG (show 1 ≤ 6 by norm_num)
        (w087197 hL hX (w116749 hG hX 0 i) (w116749 hG hX 0 i)).2.2
    · exact w943701 hG hL hX w197245 _ _ _
    · exact w037179 hG (show 4 ≤ 6 by norm_num) (w336113 hG hL hX s)
    · exact w037179 hG (show 5 ≤ 6 by norm_num)
        (w087197 hL hX (w336113 hG hL hX none) (w336113 hG hL hX none)).2.2

theorem w304035 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.v908891 hX w107538).n) : w913216 (w336478 G g) (X.v908891 hX w107538).x (X.w446290 hX w107538 b ε φ i) :=
  w913216.mono (hG.w324033 (show 4 ≤ 40 by norm_num) le_rfl)
    (w042227 hG hL hX (show 1 ≤ 3 by norm_num) (w832571 hG hL hX b ε φ _))

theorem w767781 : w260337 (w336478 G g) (X.v908891 hX w107538) (X.w037091 hX w107538) := by
  have hx : (X.v908891 hX w107538).x ∘ X.w037091 hX w107538 = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => w595514 hX _
  have w478513 : G^[1] g ≤ w336478 G g := hG.w324033 (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => w002415 _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ w336478 G g
    have := w199376 hX
    have : g < G^[1] g := hG.v269580 g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact w823860 _ (w854558.mono w478513 (w592000 hG hL hX b))

theorem w329732 (i : Fin ((X.v908891 hX w107538).n + 1)) :
    w913216 (w336478 G g) (X.v908891 hX w107538).x (X.v124024 hX w107538 i / X.v124024 hX w107538 0) := by
  have h0 : X.v124024 hX w107538 0 = 1 := by simp [v124024]
  rw [h0, div_one]
  refine w913216.mono (hG.w324033 (show 7 ≤ 40 by norm_num) le_rfl)
    (w042227 hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact w037179 hG (show 1 ≤ 6 by norm_num) (w615794 hL hX (Or.inr h0))
  | succ i =>
    simp only [v124024, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact w116749 hG hX 6 _
    · show w854558 _ _ (X.f (some s) / X.f none)
      have hi := (w087197 hL hX (w336113 hG hL hX none) (w336113 hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (w087197 hL hX (w037179 hG (show 4 ≤ 5 by norm_num) (w336113 hG hL hX (some s))) hi).2.1

theorem w101087 : Fintype.card X.w263514 ≤ w336478 G g :=
  (w232558 hG hX).trans (hG.w324033 (show 3 ≤ 40 by norm_num) le_rfl)

end w387988.w430892.w698835.v861911
