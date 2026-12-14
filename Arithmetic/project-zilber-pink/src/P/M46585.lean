module
public import P.M45971
public import P.M77145
public import P.M65263
public import P.M47067
public import P.M22129

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace w708013

theorem w541497 {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : w778835 D q) :
    ρ (w136914 b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold w136914
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem w577046 {q : ℕ} (b : Module.Basis D ℤ O) (x : w778835 D q) (j : D) :
    b.repr (w136914 b x) j = ((x j).val : ℤ) := by
  unfold w136914
  rw [Module.Basis.repr_sum_self]

theorem w633201 {q q' : ℕ} (b : Module.Basis D ℤ O) (x : w778835 D q) (y : w778835 D q') (v : ℕ) (j : D) :
    w251105 b x (-(v : ℤ) • w136914 b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • w136914 b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, w577046]

theorem w275094 {Γ : Type} (g : w328301) {Z : w131897 → Γ} (w512847 : Loc Z) (P : Γ → Prop) :
    v780494 (fun ω => P (w205776 g Z ω)) = v780494 (fun ω => P (Z ω)) :=
  w428642 g (w512847.comp P)

theorem w318502 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def w141923 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem w741170 {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (w141923 b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, w318502, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end w708013

open w708013

theorem w739627 (b : Module.Basis D ℤ O) [Nonempty D] {q w128421 k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ w128421) (hbq : w128421 ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * w128421) (hq' : q' = q / Nat.sqrt q)
    {L : w131897 → w778835 D q} (hL : w369767 L) :
    ∃ (X : w131897 → w778835 D q₀) (Y : w131897 → w778835 D q'), w369767 (v908891 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ w128421 → ∀ ρ : O →+* ZMod m, ∃ E E₀ : w131897 → ZMod m,
        w369767 (v908891 E E₀) ∧ Indep E₀ (v908891 L E) ∧
        v780494 (fun ω => E ω ≠ ρ (w136914 b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        v780494 (fun ω => E₀ ω ≠ ρ (w136914 b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / w128421 ∧
        ∀ v : ℕ, v ≤ k → v780494 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (w136914 b (w251105 b (X ω) (-(v : ℤ) • w136914 b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / w128421 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have w161208 := (w834876 (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, w832117⟩ : ∃ ℓ : w131897 → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : w369767 ℓ := w832117 ▸ w161208.1 j₀
  obtain ⟨X₁, Y₁, w217373, hE⟩ := w840425 (k := k) hb hbq hq₀ hq' hℓ
  have w745764 := fun i : Fin w128421 => hE (i.val + 1) i.isLt
  choose E E₀ w952469 using w745764
  have hX₁ : Loc X₁ := (w250976.1 w217373).1.1
  have w019538 : Loc Y₁ := (w250976.1 w217373).2.1.1
  have w076789 : ∀ i, Loc (E i) := fun i => (w250976.1 (w952469 i).1).1.1
  have w593863 : ∀ i, Loc (E₀ i) := fun i => (w250976.1 (w952469 i).1).2.1.1
  have w791558 : Loc (v908891 X₁ (v908891 Y₁ (fun ω i => v908891 (E i) (E₀ i) ω))) :=
    hX₁.v908891 (w019538.v908891 (Loc.v361912 fun i => (w952469 i).1.1))
  obtain ⟨g, w995718, w295084, -⟩ := w198759 (L := fun j ω => L ω j) hL (Z := fun _ : w131897 => ())
    (v724198.w873154 hL.1) hℓ w791558
  have w143720 : w380137 fun j => w205776 (g j) (v908891 X₁ (v908891 Y₁ (fun ω i => v908891 (E i) (E₀ i) ω))) :=
    w908958 w295084 (fun _ => Prod.snd)
  refine ⟨fun ω j => w205776 (g j) X₁ ω, fun ω j => w205776 (g j) Y₁ ω, ?_, ?_⟩
  · have hT : w369767 fun ω j => v908891 (w205776 (g j) X₁) (w205776 (g j) Y₁) ω :=
      w834876.2 ⟨fun j => w217373.w205776 (g j), w908958 w143720 (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w063112.w523873 hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := w952469 ⟨i, hm⟩
  have w887421 : w380137 fun j => v908891 (w205776 (g j) (E ⟨i, hm⟩)) (w205776 (g j) (E₀ ⟨i, hm⟩)) :=
    w908958 w143720 (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * w205776 (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * w205776 (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : w369767 fun ω j => v908891 (w205776 (g j) (E ⟨i, hm⟩)) (w205776 (g j) (E₀ ⟨i, hm⟩)) ω :=
      w834876.2 ⟨fun j => hU.w205776 (g j), w887421⟩
    exact hP.comp (w904530 (w141923 b ρ) (w741170 b ρ))
  · have w260200 : ∀ j, Indep (w205776 (g j) (E₀ ⟨i, hm⟩)) (v908891 (fun ω => L ω j) (w205776 (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (w205776 (g j) (E₀ ⟨i, hm⟩)) (v908891 (w205776 (g j) ℓ) (w205776 (g j) (E ⟨i, hm⟩))) := by
        refine (hI.w205776 (g j)).mono (w063112.w656511 _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [w995718 j] at hj
    have hAB : w380137 fun j => v908891 (w205776 (g j) (E₀ ⟨i, hm⟩)) (v908891 (fun ω => L ω j) (w205776 (g j) (E ⟨i, hm⟩))) :=
      w908958 w295084 (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (w241625 hAB w260200).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc v780494 (fun ω => ∑ j, ρ (b j) * w205776 (g j) (E ⟨i, hm⟩) ω ≠ ρ (w136914 b (L ω)))
        ≤ v780494 (fun ω => ∃ j ∈ Finset.univ, w205776 (g j) (E ⟨i, hm⟩) ω ≠
            (((w205776 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine v724198.w344807 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [w541497]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (w995718 j) ω]
      _ ≤ ∑ j, v780494 (fun ω => w205776 (g j) (E ⟨i, hm⟩) ω ≠ (((w205776 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          w370327 _ _
      _ = ∑ _j : D, v780494 (fun ω => E ⟨i, hm⟩ ω ≠ w398963 (i + 1) (w080701.w136914 ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => w275094 (g j) ((w076789 ⟨i, hm⟩).v908891 hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc v780494 (fun ω => ∑ j, ρ (b j) * w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (w136914 b (fun j => w205776 (g j) Y₁ ω)))
        ≤ v780494 (fun ω => ∃ j ∈ Finset.univ, w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((w205776 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine v724198.w344807 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [w541497]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, v780494 (fun ω => w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠ (((w205776 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          w370327 _ _
      _ = ∑ _j : D, v780494 (fun ω => E₀ ⟨i, hm⟩ ω ≠ w398963 (i + 1) (w080701.w136914 Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => w275094 (g j) ((w593863 ⟨i, hm⟩).v908891 w019538)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / w128421 := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v w573381
    calc v780494 (fun ω => ∑ j, ρ (b j) * w205776 (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (w136914 b (w251105 b (fun j => w205776 (g j) X₁ ω) (-(v : ℤ) • w136914 b (fun j => w205776 (g j) Y₁ ω)))))
        ≤ v780494 (fun ω => ∃ j ∈ Finset.univ, w205776 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((w205776 (g j) X₁ ω + ((-(v : ℤ) * ((w205776 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine v724198.w344807 fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [w541497]
          simp only [w633201]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, v780494 (fun ω => w205776 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * w205776 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((w205776 (g j) X₁ ω + ((-(v : ℤ) * ((w205776 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          w370327 _ _
      _ = ∑ _j : D, v780494 (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            w398963 (i + 1) (w080701.w136914 (v156606 X₁ fun ω' => -(v : ℤ) * w080701.w136914 Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => w275094 (g j) ((w076789 ⟨i, hm⟩).v908891 ((w593863 ⟨i, hm⟩).v908891 (hX₁.v908891 w019538)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / w128421 := Finset.sum_le_sum fun _ _ => h3 v w573381
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end w883580.Field
