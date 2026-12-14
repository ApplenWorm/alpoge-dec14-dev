module

public import P.M09304
public import P.M90102

namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w517465 w660159 w526740)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253.w357961.w080701.w703576.w517465
export _root_.w357961.w080701.w703576.w517465 (map)
end w357961.w534253.w357961.w080701.w703576.w517465
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w904530 w922614 w834876)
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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
open _root_.w357961.w080701.w703576

def v749107 (G : w583508 W j) (c : Prop) [Decidable c] : w583508 W (j + 1) :=
  fun L => if c then w419586 G L else G.up (j + 1) L

theorem w090382 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) (d : ℕ) :
    w251783 G g s d = w381257 (Finset.range d) fun l => v749107 G (l ∈ s) (w864189 (v099498 g l)) := rfl

theorem w795465 (G : w583508 W j) {c : Prop} [Decidable c] (hc : c) : v749107 G c = w419586 G :=
  funext fun _ => by simp [v749107, hc]

theorem w000785 (G : w583508 W j) {c : Prop} [Decidable c] (hc : ¬c) : v749107 G c = G.up (j + 1) :=
  funext fun _ => by simp [v749107, hc]

theorem w142250 (g : w234091 p j) (l : ℕ) : w369767 (w864189 (v099498 g l)) := w501424 (w479567 g l)

theorem w618105 (g : w234091 p j) (s : Finset ℕ) : w380137 fun i : s => w864189 (v099498 g i) :=
  (w834876.1 (w407738 g (Function.Embedding.subtype (· ∈ s)))).2

theorem w196831 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) : w380137 fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (w834876.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem w644385 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → w131897 → Γ} (hE : w369767 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    w369767 (v908891 (E a) (E b)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem w571633 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    w369767 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have w713276 : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w w713276 (by simpa [F] using congrFun hvw i)
    · exact w713276 i hi
  convert hE.comp (w546029 (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem w904875 {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (w131897 → Γ) → W.M.F} (hxy : Le x y)
    {L L' : w131897 → Γ} (hL : w369767 (v908891 L L')) (k : ℕ) :
    w903466.box (x fun ω => L ω + k * L' ω) (y L') = w903466.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : w369767 (v908891 (fun ω => L ω + k * L' ω) L') := hL.comp (w546029
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem w514360 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    v489398 q ι (∑ β, c β • a β) = v957874 c fun β => v489398 q ι (a β) := by
  funext ω
  simp only [v489398, v957874]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem w041120 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → w131897 → R) (a : σ) (r : σ → R) :
    (fun α => v957874 (M.updateRow a r α) E) = Function.update (fun α => v957874 (M α) E) a (v957874 r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : w131897 → ZMod (p ^ (j + 1))}

include h hG

theorem w428192 : w762319 (v749107 G c) :=
  if hc : c then w795465 G hc ▸ hG.w628497 h else w000785 G hc ▸ (hG.w649889 h (Nat.le_succ j)).1

theorem w741062 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : w369767 L) :
    v749107 G c (fun ω => β * L ω) = v749107 G c L :=
  if hc : c then w795465 G hc ▸ hG.w665601 h β hL
  else w000785 G hc ▸ (hG.w649889 h (Nat.le_succ j)).2.2.2.1 β L hL

theorem w246620 (hc : c → c') : Le (v749107 G c) (v749107 G c') := by
  by_cases h1 : c
  · rw [w795465 G h1, w795465 G (hc h1)]; exact hG.w792557 h
  · rw [w000785 G h1]
    by_cases h2 : c'
    · rw [w795465 G h2]; exact hG.w246753
    · rw [w000785 G h2]; exact (hG.w649889 h (Nat.le_succ j)).2.1

theorem w012682 : Le (v749107 G c) (w851296 W) :=
  if hc : c then w795465 G hc ▸ hG.w310133 h else w000785 G hc ▸ (hG.w649889 h (Nat.le_succ j)).2.2.1

theorem w127147 (hL : w369767 (v908891 L L')) :
    v749107 G c (fun ω => L ω + p * L' ω) ⊞₂ v749107 G c' L' = v749107 G c L ⊞₂ v749107 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact w904875 (w246620 h hG (fun _ => hd)) hL p
    · rw [w795465 G hc, w000785 G hd]; exact hG.w167717 h hL
  · exact w904875 (w246620 h hG (fun e => absurd e hc)) hL p

theorem w296547 (hL : w369767 L) : w521195 (v749107 G c L) ∧ v050344 L (v749107 G c L) :=
  ⟨(w428192 h hG).w252960 L hL, fun g hg => by rw [(w428192 h hG).eqv g L hL, hg]⟩

theorem w060828 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : v749107 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ v749107 G (b ∈ s) (E b) =
      v749107 G (a ∈ s) (E a) ⊞₂ v749107 G (b ∈ s) (E b))
    {E' : σ → w131897 → ZMod (p ^ (j + 1))}
    (w745764 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    w369767 (fun ω α => E' α ω) ∧
      w381257 Finset.univ (fun α => v749107 G (α ∈ s) (E' α)) =
        w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α) := by
  have hU : w369767 (fun ω α => E' α ω) := w745764 ▸ w571633 hE a (fun v => v a + m * v b)
    fun v w w713276 hvw => add_right_cancel (w713276 b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → w131897 → _}, (w369767 fun ω α => F α ω) →
      w517465 Finset.univ fun α => v749107 G (α ∈ s) (F α) := fun hF =>
    w526740 (w196831 hF) fun i _ => w296547 h hG ((w834876.1 hF).1 i)
  rw [(fl hU).w431323 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).w431323 (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst w745764
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact w660159 fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem w881546 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, w117678 p 0 (M a b) = 0) :
    w381257 Finset.univ (fun α => v749107 G (α ∈ s) (v957874 (M α) E)) =
      w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α) := by
  have w411955 : ∀ a b, v957874 (a + b) E = fun ω => v957874 a E ω + v957874 b E ω :=
    fun a b => funext fun ω => by simp [v957874, add_mul, Finset.sum_add_distrib]
  have w336226 : ∀ t (a : σ → _), v957874 (t • a) E = fun ω => t * v957874 a E ω :=
    fun t a => funext fun ω => by simp [v957874, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => v957874 (g.updateRow l r β) E ω) = v957874 (g l) E ω),
      (w369767 fun ω α => v957874 (g.updateRow l r α) E ω) → w369767 fun ω α => v957874 (g α) E ω := by
    intro g l r φ hφ hw hn
    convert w571633 hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have w728376 : w369767 fun ω α => v957874 (M α) E ω := by
    convert hE.comp (w546029 (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine w922614 s (fun g => (w369767 fun ω α => v957874 (g α) E ω) →
      w381257 Finset.univ (fun α => v749107 G (α ∈ s) (v957874 (g α) E)) =
        w381257 Finset.univ fun α => v749107 G (α ∈ s) (E α))
    (fun _ => w660159 fun α _ => by
      rw [show v957874 ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [v957874, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs w728376
  · intro g l β ih hn
    have hp : w369767 fun ω α => v957874 (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [w336226]) hn
    rw [← ih hp]
    refine w660159 fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, w336226]; exact w741062 h hG β ((w834876.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' w394419 ih hn
    have hp : w369767 fun ω α => v957874 (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w w573381 hvw => sub_left_inj.1 (w573381 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, w411955]) hn
    rw [← ih hp]
    refine (w060828 h hG s hp hll' 1 ?_ ?_).2
    · have hle := w246620 h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (w644385 hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, w411955, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : w369767 fun ω α => v957874 (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w w573381 hvw => sub_left_inj.1 (w573381 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, w411955, w336226]) hn
    rw [← ih hp]
    refine (w060828 h hG s hp hll' p (w127147 h hG (w644385 hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, w411955, w336226, Matrix.updateRow_ne]

theorem w992815 (g : w234091 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    w517465 s fun l => v749107 G (c l) (w864189 (v099498 g l)) :=
  w526740 (w618105 g s) fun i _ => w296547 h hG (w142250 g i)

theorem w028007 (g : w234091 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    w251783 G g s d = w381257 Finset.univ fun α : Fin d => v749107 G ((π α : ℕ) ∈ s) (w864189 (v099498 g (π α))) := by
  have hfl : w517465 Finset.univ fun α : Fin d => v749107 G ((α : ℕ) ∈ s) (w864189 (v099498 g α)) :=
    w526740 (w196831 (w407738 g Fin.valEmbedding)) fun i _ => w296547 h hG (w142250 g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [w090382, hr, w517465.map _ (w992815 h hG g _ (· ∈ s))]
  have e := w517465.map (s := Finset.univ)
    (u := fun α : Fin d => v749107 G ((α : ℕ) ∈ s) (w864189 (v099498 g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem w121544 {g g' : w234091 p j} {s s' : Finset ℕ} {d : ℕ} {w053045 : Submodule (ZMod p) (v954643 p)}
    (ha : v976633 g s d w053045) (ha' : v976633 g' s' d w053045) : w251783 G g' s' d = w251783 G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := w227578 ha ha'
  have hU := w407738 g (Fin.valEmbedding (n := d))
  rw [w028007 h hG g' s' π, w028007 h hG g s (Equiv.refl _)]
  have key := w881546 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (w660159 fun α _ => ?_).trans (key.trans (w660159 fun α _ => ?_))
  · rw [hfr α]; simp only [w864189, w514360]; simp [v749107, hπ α]
  · simp [v749107]; congr

end w703576

open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d : ℕ}

include h hG

theorem w573309 {g : w234091 p j} {s} (ha : v976633 g s d w053045) : w332852 G w053045 d = w251783 G g s d := by
  rw [w332852, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact w703576.w121544 h hG ha
    (Exists.choose_spec (p := fun w648733 : w234091 p j × Finset ℕ => v976633 w648733.1 w648733.2 d w053045) ⟨(g, s), ha⟩)

end w357961.w534253.w357961.w080701
