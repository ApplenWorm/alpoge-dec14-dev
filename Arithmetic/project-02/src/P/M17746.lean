module

public import P.M25422
import P.M39052
import P.M73292

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem w738040.w361804 (N : w738040.{0} ℤ) (h : N.w733139) :
    ∃ T : v556251, Nonempty (N.v463352 T.tow738040) :=
  (w145762.v153612 w145762.w019171).elim fun r => ⟨w145762.v417229 r h, ⟨w145762.v939934 r h⟩⟩

namespace v556251
variable {C : v556251} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem w103770 (φ : ℝ) : C.w857491 φ (C.o.pow ι) = C.tow738040.w206993 φ ι := C.w056433 φ ⟨_, C.w217317 ι⟩

private theorem w005440 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.w247121 φ S = C.w247121 φ S') : S = S' :=
  le_antisymm (w733473 hS hS' fun φ => h φ ▸ le_sup_left) (w733473 hS' hS fun φ => h φ ▸ le_sup_left)

private theorem w190981 (t φ : ℝ) (hS : S ∈ C.C ι) : C.w247121 φ (C.w857491 t S) = C.w857491 t (C.w247121 (φ - t) S) :=
  C.w774946 t φ S hS

private theorem w976464 {φ : ℝ} (h : 0 ≤ φ) : C.w247121 φ C.o = C.o := by
  rw [w247121, w103770, sup_eq_left]
  simpa only [w145762.w421998, v747052.Sub.w972527] using w145762.w135178 (N := C.tow738040) (ι := Unit) h
end v556251

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

private theorem w161366.v607141 {τ : w791443 T} (P : τ.w161366) {C : v556251} (e : P.N.v463352 C.tow738040) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.w003027 (P.U l ⊔ P.N.w206993 φ Unit) (C.w247121 φ V) := by
  have self : ∀ φ : ℝ, e.w003027 (P.U l ⊔ P.N.w206993 φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.w003027 (P.U l ⊔ P.N.w206993 φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.w857491 φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').v479243 (e.w028487 φ)
    rwa [sup_assoc, sup_eq_right.2 (w145762.w135178 h), ← v556251.w103770] at this
  obtain ⟨V, hV, w054873⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).v509008)
    fun n => (self n).v633342 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← w054873, sup_assoc, sup_eq_right.2 (v556251.w884251 (Nat.le_ceil φ) v556251.w909028)] at this

theorem w161366.w719132 {τ : w791443 T} (P : τ.w161366) {C : v556251} (e : P.N.v463352 C.tow738040) :
    Nonempty τ.Real := by
  choose V mem hV using P.v607141 e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, w231934 := ?_, w565971 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact v556251.w733473 (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← w145762.w421998, ← P.w231934, neg_zero]
      exact le_antisymm (P.mono (τ.w836975 0 le_rfl _)) (P.mono (τ.w842307 _))
    refine v556251.w005440 (mem _) (v747052.Sub.w972527 C.o ▸ v556251.w909028) fun φ => (hV τ.o φ).v633342 ?_
    rw [ho, v556251.w247121, v556251.w103770]
    simpa only [v747052.Sub.w972527] using e.w239380.v479243 (e.w028487 (ι := Unit) φ)
  · refine v556251.w005440 (mem _) (C.w647272 _ _ (mem l)) fun φ => (hV _ φ).v633342 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.w056433] at this
    rw [v556251.w190981 _ _ (mem l)]
    simpa only [neg_neg] using this
  · have w228978 : ∀ {M : v747052.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (v747052.Sub.v814383 v fun i => U i ⊔ O) ⊔ O.pow ρ = v747052.Sub.v814383 v U ⊔ O.pow ρ := fun U O => by
      rw [w145762.w898605, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => w145762.w084317 _ O))
    have := (w738040.v463352.w003027.w898605 v (fun i => hV (l i) φ) (e.w028487 φ)).w907786
    simp only [v556251.w247121, v556251.w103770] at this ⊢
    rw [← w145762.w075624 (ι := ρ), ← w145762.w075624 (ι := ρ), w228978, w228978, w145762.w075624, w145762.w075624] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem w288850 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem w018327 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.w857491 (φ i) R.C.o) :
    (v747052.Sub.v814383 v fun i => R.C.w247121 (φ i) (R.U (l i))) = v747052.Sub.v814383 (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [w145762.w031894, h₁, h₂, v556251.w247121, w145762.w898605, v747052.Sub.w972527]

private theorem w819844 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (v747052.Sub.v814383 v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (v747052.Sub.v814383 v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.U (l i)) = R.C.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (v556251.w078413 hl)
    ((v556251.w078413 hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.w677320 {τ : w791443 T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.w696799 Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have w800729 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.w857491 t (R.U (ψ g l)) := fun g t l => by
    rw [R.w288850 (shift g _ l), R.w565971, neg_neg]
  have w054873 : ∀ t φ l, R.C.w247121 (φ + t) (R.C.w857491 t (R.U l)) = R.C.w857491 t (R.C.w247121 φ (R.U l)) := fun t φ l => by
    rw [v556251.w190981 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.w677320 (fun p : T × ℝ => R.C.w247121 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.w288850 (one p.1)]) (fun g h p => by simp only [R.w288850 (mul g h p.1)])
    (fun g ρ κ _ _ v α w573381 => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.w018327 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.w565971, neg_neg, R.w231934]
      have e₂ := R.w018327 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, w800729, R.w288850 (base g), R.w231934]
      rw [e₁, e₂]
      exact R.w819844 _ (e₂ ▸ R.C.tow738040.w119062 w573381 fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.tow738040.w119062 w573381 fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.w231934, v556251.w976464 le_rfl], fun g => by
      simp only [R.w288850 (base g), R.w231934, v556251.w976464 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.w565971, neg_neg, w054873], fun g => by simp only [w800729, w054873]⟩
  refine ⟨a, fun g l => v556251.w005440 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), v556251.w247121, v556251.w247121, a.sup g _ (R.mem l) _ (R.C.w647272 _ _ v556251.w909028),
    a.w857491 g _ _ v556251.w909028, a.o]
end w791443

end w357961
