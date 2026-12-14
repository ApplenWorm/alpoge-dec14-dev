module

public import P.M16159
public import P.M52599

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section w067722
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → w131897 → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem w369767.surjective {Z : w131897 → Γ} (h : w369767 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [v780494, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem w369767.w461396 {Z Z' : w131897 → Γ} (h : w369767 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : w369767 Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (w546029 _)

theorem w263571 (he : w369767 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    w369767 (v908891 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (w546029 (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem w133732 (he : w369767 fun ω a => e a ω) (P : τ → Prop) {Z : w131897 → Δ} {Z' : w131897 → Θ}
    (w512847 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (w250976.1 (w263571 he P)).2.2.mono (fun ω ω' h => w512847 ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem w644385 {E₁ E₂ : w131897 → Γ} : (w369767 fun ω α => ![E₁, E₂] α ω) ↔ w369767 (v908891 E₁ E₂) := by
  refine ⟨fun h => h.comp (w546029 (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (w546029 (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
theorem w845605 (he : w369767 fun ω a => e a ω) (s : Finset τ) {Z : w131897 → Δ}
    (w512847 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : w851296 W Z = w381257 s fun a => w851296 W (e a) := by
  obtain ⟨w405995, ind⟩ := w834876.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := w525773 (W := W) ind fun a => ⟨w386961 (w405995 a).1, w866599 (w405995 a).1⟩
  have key : w851296 W (fun ω (a : s) => e a ω) = w381257 s fun a => w851296 W (e a) := by
    clear w512847
    induction s using Finset.induction_on with
    | empty =>
      rw [w715694, ← w246748 (W := W) ()]
      exact w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [w665105 flat ha fun b _ => mem b, ← ih, ← (w878789 (w133732 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine w715882 (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact w715882 (fun ω ω' h => (w512847 ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (w512847 ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem w075432 {Z : w131897 → Δ} {Z' : w131897 → Θ} (h : Indep Z Z') {y : W.M.F} (hy : v050344 Z y) :
    w530770 y (w851296 W (v908891 Z Z')) = w530770 y (w851296 W Z) ∧ w530770 y (w851296 W Z') = 0 := by
  have zero : w521195 (0 : W.M.F) := fun u _ => (w468558 u).le
  have prod := (w986775 h.symm (w386961 h.2.1) zero (by simpa using w386961 h.2.1) (w866599 h.2.1)
    (w140289 Z').1.zero (w866599 h.1) hy).2.1
  refine ⟨?_, by rw [w044525, w145035 h.symm (w386961 h.2.1) (w866599 h.2.1) hy]⟩
  rw [(w878789 h).1, w661912, w044525, w044525 y]
  simpa using prod
end w067722

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem w459080 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p i x = v040221 p i y ↔ ∀ k < i, w117678 p k x = w117678 p k y := by
  refine ⟨fun h k hk => by rw [← w480008 hk hi, h, w480008 hk hi], fun h => (w510632 i).1 ?_⟩
  funext k
  simp only [w480008 k.2 hi, h k k.2]

def w111980 (a : σ → ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (w510632 n)).symm fun i : Fin n => w020511 i a E ω
theorem w302150 (a : σ → ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    w117678 p i ∘ w111980 a E = w020511 i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (w510632 n)).apply_symm_apply fun i : Fin n => w020511 i a E ω) ⟨i, hi⟩

def w933111 (E L : σ → w131897 → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, v040221 p i (E α ω) = v040221 p i (E α ω')) ↔ ∀ α, v040221 p i (L α ω) = v040221 p i (L α ω')

variable [DecidableEq σ] {E L : σ → w131897 → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem w933111.v569334 (h : w933111 E L) (ω ω' : w131897) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [w517652, funext_iff] using h n le_rfl ω ω'
theorem w933111.w405995 (h : w933111 E L) (hE : w369767 fun ω α => E α ω) : w369767 fun ω α => L α ω := hE.w461396 h.v569334

private theorem w545870 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem w210828 (E : σ → w131897 → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    w933111 E fun α => v957874 (g α) E := fun i hi ω ω' => by
  simpa only [w659106 hi, v957874, map_sum, map_mul] using w545870 (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem w790421 (x : ZMod (p ^ (n + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [w117678]

theorem w259813 (E : σ → w131897 → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    w933111 E fun α => w111980 (g α) E := fun i hi ω ω' => by
  simp only [w459080 hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (w302150 (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, w020511, v957874, w790421, Function.comp_apply] using w545870 _ hg _ _

theorem w775807 (hE : w369767 fun ω α => E α ω) :
    w369767 fun ω (a : σ × Fin n) => (w117678 p a.2 ∘ E a.1) ω :=
  hE.comp (w546029 ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (w510632 n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end w357961.w080701
