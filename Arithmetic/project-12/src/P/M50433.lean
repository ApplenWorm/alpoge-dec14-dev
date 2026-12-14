module

public import P.M66744
public import P.M90102

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
def v749107 (G : w583508 W j) (c : Prop) [Decidable c] : w583508 W (j + 1) := fun L => if c then w419586 G L else G.up (j + 1) L
theorem w090382 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) (d : ℕ) :
    w251783 G g s d = w381257 (Finset.range d) fun l => v749107 G (l ∈ s) (w864189 (v099498 g l)) := rfl
theorem w795465 (G : w583508 W j) {c : Prop} [Decidable c] (hc : c) : v749107 G c = w419586 G := funext fun _ => ite_eq_left hc
theorem w000785 (G : w583508 W j) {c : Prop} [Decidable c] (hc : ¬c) : v749107 G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem w142250 (g : w234091 p j) (l : ℕ) : w369767 (w864189 (v099498 g l)) := w501424 (w479567 g l)
theorem w618105 (g : w234091 p j) (s : Finset ℕ) : w380137 fun i : s => w864189 (v099498 g i) :=
  (w834876.1 (w407738 g (Function.Embedding.subtype (· ∈ s)))).2
theorem w196831 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) : w380137 fun i : (Finset.univ : Finset σ) => E i :=
  (w834876.1 (hE.comp (w546029 (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem w644385 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : w369767 (v908891 (E a) (E b)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem w571633 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    w369767 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (w546029 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem w514360 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    v489398 q ι (∑ β, c β • a β) = v957874 c fun β => v489398 q ι (a β) := by
  classical
  funext ω
  rw [v957874]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [v489398]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, w964112, w246463, ← ih]
theorem w041120 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → w131897 → R)
    (a : σ) (r : σ → R) :
    (fun α => v957874 (M.updateRow a r α) E) = Function.update (fun α => v957874 (M α) E) a (v957874 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : w131897 → ZMod (p ^ (j + 1))}
include h hG
theorem w428192 : w762319 (v749107 G c) := by
  by_cases hc : c
  exacts [w795465 G hc ▸ hG.w628497 h, w000785 G hc ▸ (hG.w649889 h j.le_succ).1]
theorem w741062 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : w369767 L) : v749107 G c (fun ω => β * L ω) = v749107 G c L := by
  by_cases hc : c
  exacts [w795465 G hc ▸ hG.w665601 h β hL, w000785 G hc ▸ (hG.w649889 h j.le_succ).2.2.2.1 β L hL]
theorem w246620 (hc : c → c') : Le (v749107 G c) (v749107 G c') := by
  by_cases h₁ : c
  · rw [w795465 G h₁, w795465 G (hc h₁)]
    exact hG.w792557 h
  by_cases h₂ : c'
  · rw [w000785 G h₁, w795465 G h₂]
    exact hG.w246753
  · rw [w000785 G h₁, w000785 G h₂]
    exact (hG.w649889 h j.le_succ).2.1
theorem w012682 : Le (v749107 G c) (w851296 W) := by
  by_cases hc : c
  exacts [w795465 G hc ▸ hG.w310133 h, w000785 G hc ▸ (hG.w649889 h j.le_succ).2.2.1]
theorem w127147 (hL : w369767 (v908891 L L')) :
    v749107 G c (fun ω => L ω + p * L' ω) ⊞₂ v749107 G c' L' = v749107 G c L ⊞₂ v749107 G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (w246620 h hG hc).v246168 (w428192 h hG).eqv (w428192 h hG).eqv p hL
  · rw [w795465 G (Classical.not_imp.1 hc).1, w000785 G (Classical.not_imp.1 hc).2]
    exact hG.w167717 h hL
theorem w296547 (hL : w369767 L) : w521195 (v749107 G c L) ∧ v050344 L (v749107 G c L) := ⟨(w428192 h hG).w252960 L hL, (w428192 h hG).eqv.v062926 hL⟩

theorem w060828 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : v749107 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ v749107 G (b ∈ s) (E b) = v749107 G (a ∈ s) (E a) ⊞₂ v749107 G (b ∈ s) (E b))
    {E' : σ → w131897 → ZMod (p ^ (j + 1))} (w745764 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    w369767 (fun ω α => E' α ω) ∧
      w381257 Finset.univ (fun α => v749107 G (α ∈ s) (E' α)) = w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α) := by
  have u : w369767 fun ω α => E' α ω :=
    w745764 ▸ w571633 hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → w131897 → ZMod (p ^ (j + 1))}, w369767 (fun ω α => E α ω) →
      w517465 Finset.univ fun α => v749107 G (α ∈ s) (E α) := fun hE =>
    w526740 (w196831 hE) fun α _ => w296547 h hG ((w834876.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).w431323 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).w431323 (Finset.mem_univ a) (Finset.mem_univ b) hab, w745764, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (w660159 fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem w881546 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, w117678 p 0 (M a b) = 0) :
    w381257 Finset.univ (fun α => v749107 G (α ∈ s) (v957874 (M α) E)) = w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α) := by
  refine (w922614 s (fun M => w369767 (fun ω α => v957874 (M α) E ω) ∧
    w381257 Finset.univ (fun α => v749107 G (α ∈ s) (v957874 (M α) E)) = w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, v957874 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [v957874, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : v957874 ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * v957874 (M a) E ω := by
      funext ω
      simp [v957874, Finset.mul_sum, mul_assoc]
    have w215508 := w041120 M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at w215508
    refine ⟨?_, Eq.trans (w660159 fun α _ => ?_) e⟩
    · simpa only [← w215508] using w571633 u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun w215508 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, w741062 h hG β ((w834876.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := w060828 h hG s u hab 1 (by simpa only [one_mul] using w246620 h hG (by tauto) _ _ (w644385 u hab))
      ((w041120 M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [v957874, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := w060828 h hG s u hab p (w127147 h hG (w644385 u hab))
      ((w041120 M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [v957874, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem w992815 (g : w234091 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    w517465 s fun l => v749107 G (c l) (w864189 (v099498 g l)) :=
  w526740 (Z := fun l => w864189 (v099498 g l)) (w618105 g s) fun l _ => w296547 h hG (w142250 g l)

theorem w028007 (g : w234091 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    w251783 G g s d = w381257 Finset.univ fun α : Fin d => v749107 G ((π α : ℕ) ∈ s) (w864189 (v099498 g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [w090382, ← e]
  exact w517465.map _ (w992815 h hG g _ _)

theorem w121544 {g g' : w234091 p j} {s s' : Finset ℕ} {d : ℕ} {w053045 : Submodule (ZMod p) (v954643 p)}
    (ha : v976633 g s d w053045) (ha' : v976633 g' s' d w053045) : w251783 G g' s' d = w251783 G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := w227578 ha ha'
  have := w881546 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (w407738 g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [w028007 h hG g' s' π, w028007 h hG g s 1]
  refine (w660159 fun α _ => ?_).trans (this.trans (w660159 fun α _ => ?_))
  · simp only [v749107, hπ, row, w864189, w514360, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ}
include h hG
theorem w573309 {g : w234091 p j} {s} (ha : v976633 g s d w053045) : w332852 G w053045 d = w251783 G g s d := by
  have ex : ∃ w648733 : w234091 p j × Finset ℕ, v976633 w648733.1 w648733.2 d w053045 := ⟨(g, s), ha⟩
  rw [w332852, dite_eq_left ex]
  exact w121544 h hG ha ex.choose_spec

end w357961.w080701
