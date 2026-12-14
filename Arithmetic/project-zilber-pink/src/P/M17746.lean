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
    ∃ T : v556251, Nonempty (N.v463352 T.tow738040) := by
  obtain ⟨r⟩ := w145762.v153612 (M := N.tow924590) (w145762.w019171 (N := N))
  exact ⟨w145762.v417229 r h, ⟨w145762.v939934 r h⟩⟩

namespace v556251
variable {C : v556251} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem w103770 (φ : ℝ) : C.w857491 φ (C.o.pow ι) = C.tow738040.w206993 φ ι := C.w056433 φ ⟨_, C.w217317 ι⟩
private theorem w005440 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.w247121 φ S = C.w247121 φ S') : S = S' :=
  le_antisymm (w733473 hS hS' fun φ => h φ ▸ le_sup_left) (w733473 hS' hS fun φ => h φ ▸ le_sup_left)
private theorem w190981 (t φ : ℝ) (hS : S ∈ C.C ι) : C.w247121 φ (C.w857491 t S) = C.w857491 t (C.w247121 (φ - t) S) :=
  C.w774946 t φ S hS
private theorem w675681 : C.o ∈ C.C Unit := w972527 C.o ▸ w909028 (T := C) (ι := Unit)
private theorem w976464 {φ : ℝ} (h : 0 ≤ φ) : C.w247121 φ C.o = C.o :=
  sup_eq_left.2 ((C.w181628 φ h _ (w909028 (ι := Unit))).trans (w972527 C.o).le)
end v556251

private theorem w764671 {R : Type} [CommRing R] {M : v747052.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (v747052.Sub.v814383 v fun i => U i ⊔ W) ⊔ W.pow ρ = v747052.Sub.v814383 v U ⊔ W.pow ρ := by
  have : (v747052.Sub.v814383 v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => w145762.w084317 _ _
  rw [w145762.w898605, sup_assoc, sup_eq_right.2 this]

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

private theorem w161366.v607141 {τ : w791443 T} (P : τ.w161366) {C : v556251} (e : P.N.v463352 C.tow738040)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.w003027 (P.U l ⊔ P.N.w206993 φ Unit) (C.w247121 φ V) := by
  have hc : ∀ n : ℕ, e.w003027 (P.U l ⊔ P.N.w206993 n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.w003027 (P.N.w206993 φ Unit) (C.w857491 φ (C.o.pow Unit)) := fun φ => by rw [v556251.w103770]; exact e.w028487 φ
  obtain ⟨V, hV, w361248⟩ := C.limit _ (fun n => (hc n).v509008) fun n => (hc n).v633342 (by
    have := (hc (n + 1)).v479243 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (w145762.w135178 (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).v479243 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (w145762.w135178 hn), ← w361248, sup_assoc,
    sup_eq_right.2 (v556251.w884251 hn v556251.w909028)] at this

theorem w161366.w719132 {τ : w791443 T} (P : τ.w161366) {C : v556251} (e : P.N.v463352 C.tow738040) :
    Nonempty τ.Real := by
  choose V hV w211296 using P.v607141 e
  have w054873 : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.w003027 (P.U l ⊔ P.N.w206993 n Unit) (C.w247121 n S)) → V l = S :=
    fun hS h => v556251.w005440 (hV _) hS fun n => (w211296 _ n).v633342 (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => v556251.w733473 (hV l) (hV l') fun n =>
      le_sup_left.trans ((w211296 l n).mono (w211296 l' n) (sup_le_sup_right (P.mono hl) _))
    w231934 := w054873 v556251.w675681 fun n => ?_
    w565971 := fun ϑ l => w054873 (C.w647272 _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => w211296 p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.w206993 0 Unit := by
      rw [← P.w231934 0, neg_zero]
      exact le_antisymm (P.mono (τ.w836975 0 le_rfl _)) (P.mono (τ.w842307 _))
    rw [v556251.w976464 n.cast_nonneg, ho, sup_eq_left.2 (w145762.w135178 n.cast_nonneg), ← v556251.w972527 C.o,
      ← v556251.w033000 v556251.w909028, v556251.w103770]
    exact e.w028487 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (w211296 l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.w206993 (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.w056433 (-ϑ) ⟨_, (w211296 l (n + ϑ)).v509008⟩
    rw [neg_neg] at h2
    have := (w211296 l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← v556251.w190981 _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := w738040.v463352.w003027.w898605 v (fun i => w211296 (l i) φ) (e.w028487 (ι := ρ) φ)
    simp only [v556251.w247121] at key
    rw [← w145762.w075624 (N := P.N) (ι := ρ) φ, w764671, ← w145762.w075624 (N := C.tow738040) (ι := ρ) φ,
      ← v556251.w103770 (ι := Unit), v556251.w972527 C.o, w764671] at key
    rw [v556251.w247121, v556251.w943659 φ v556251.w675681, ← w145762.w075624 (N := P.N) (ι := ρ) φ]
    exact key.w907786

namespace Real
variable {τ} (R : τ.Real)

private theorem w288850 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem w018327 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.w857491 (φ i) R.C.o) :
    (v747052.Sub.v814383 v fun i => R.C.w247121 (φ i) (R.U (l i))) = v747052.Sub.v814383 (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [w145762.w031894]
  simp only [v556251.w247121, v556251.w972527, h₁, h₂]
  exact w145762.w898605 v _ _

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
  have w683248 : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.w857491 φ R.C.o := fun φ => by rw [R.w565971, R.w231934, neg_neg]
  have w004207 : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.w857491 φ R.C.o := fun g φ => by
    rw [R.w288850 (shift g _ _), R.w565971, R.w288850 (base g), R.w231934, neg_neg]
  obtain ⟨a, ha⟩ := R.C.w677320 (fun p : T × ℝ => R.C.w247121 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.w288850 (one p.1)])
    (fun g h p => by simp only [R.w288850 (mul g h p.1)])
    (fun g ρ κ _ _ v α w573381 => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.w018327 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => w004207 g _
      have e₂ := R.w018327 v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => w683248 _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (v747052.Sub.v814383 v fun i => R.C.w247121 (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.tow738040.w119062 w573381 fun i => R.C.w830435 _ _ (R.mem _)
      show R.C.tow738040.w907786 (v747052.Sub.v814383 v fun i => R.C.w247121 (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.w819844 _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.w231934, v556251.w976464 le_rfl], fun g => by
      simp only [R.w288850 (base g), R.w231934, v556251.w976464 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.w565971, neg_neg, v556251.w190981 _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.w288850 (shift g _ _), R.w565971, neg_neg, v556251.w190981 _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => v556251.w005440 (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.w647272 _ _ v556251.w909028), a.w103770]
  rfl
end w791443

end w357961
