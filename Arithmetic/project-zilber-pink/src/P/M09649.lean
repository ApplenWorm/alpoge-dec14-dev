module

public import P.M92896

import P.M52599
import P.M90102

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w525773 w904530 w665105 w922614)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w517465)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253.w357961.w080701.w703576.w517465
export _root_.w357961.w080701.w703576.w517465 (w431323)
end w357961.w534253.w357961.w080701.w703576.w517465
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace w357961.w534253.w357961.w080701.w188164
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : w234091 p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w326862 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : w131897) :
    v489398 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => v724479 q (ι l) ω) a := rfl

theorem w014382 {R : Type} [CommRing R] (g : w666990 R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem w227578 {R : Type} [CommRing R] [Nontrivial R] {g g' : w666990 R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have w573381 : LinearIndependent R v := w014382 g s
  have hv' : LinearIndependent R v' := w014382 g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span w573381
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem w613537 (hg : w666990.w231743 g d) : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 (1 : w234091 p j) '' Finset.range d) := by
  have himage : ∀ g' : w234091 p j, v099498 g' '' ↑(Finset.range d) =
      (g' : w617383 p j ≃ₗ[ZMod (p ^ (j + 1))] w617383 p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : w617383 p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : w617383 p j ≃ₗ[ZMod (p ^ (j + 1))] w617383 p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : w617383 p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v w573381 => le ⟨v, w573381, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : w617383 p j ≃ₗ[ZMod (p ^ (j + 1))] w617383 p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : w234091 p j) : w617383 p j ≃ₗ[ZMod (p ^ (j + 1))] w617383 p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v w573381 => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, w573381⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem w597249 {a : w617383 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s)) :
    w704569 (v489398 _ ι a) fun ω (l : s) => w676138 ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [w326862]
  | add a b _ _ ha hb => simp only [w326862, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [w326862, map_smul] at ha ⊢; rw [ha]

theorem w374796 {R : Type} [CommRing R] [Fintype R] {E : σ → w131897 → R} (hE : w369767 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : w369767 fun ω α => v957874 (M α) E ω := by
  have := hM.invertible
  have w990265 : (fun ω α => v957874 (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [v957874, Matrix.mulVec, dotProduct]
  rw [w990265]
  exact w357961.w080701.w063112.w523873 hE _

theorem w644385 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → w131897 → R}
    (hE : w369767 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : w369767 (v908891 (E a) (E b)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure w759782 (x : w583508 W (j + 1)) (m : ℝ) : Prop where
  w228972 : w762319 x
  flat : Le x x
  w963061 : Le x (w851296 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, w369767 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, w369767 E → w530770 (w851296 W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : w583508 W (j + 1)) (g : w234091 p j)
    (s : Finset ℕ) : W.M.F := w381257 s fun l => x (w676138 ι g l)

variable {x y : w583508 W (j + 1)} {m : ℝ}

theorem w742412 (hx : Eqv x) (g' : w234091 p j) : w687699 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold w188164.V
  rw [w357961.w080701.w093033]
  refine w660159 fun l _ => ?_
  rw [hx _ _ (w357961.w080701.w188164.w081300 ι g l), w357961.w080701.w188164.w989463]

theorem w840221 (hx : Eqv x) (hg : w666990.w231743 g d) : w964890 (w490805 (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold w188164.V
  rw [w357961.w080701.w093033]
  refine w660159 fun l hl => ?_
  rw [hx _ _ (w357961.w080701.w188164.w081300 ι g l)]
  congr 1
  exact w357961.w080701.Renaming.w238273 hσ hdisj.symm
    (w357961.w080701.w968086 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem w394632 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) :
    w759782 (G.up (j + 1)) (j * v489123 η) :=
  let ⟨w228972, flat, w328156, unit, mass, _⟩ := w357961.w080701.w767388.w649889 h hG (Nat.le_succ j)
  ⟨w228972, flat, w328156, unit, mass⟩

theorem w079459 (hx : w762319 x) {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y :=
  w525773 (w834876.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.w252960 _ ((w834876.1 hE).1 α), Eqv.v062926 hx.eqv ((w834876.1 hE).1 α)⟩

private theorem w058963 {Γ : Type} [Fintype Γ] {E : σ → w131897 → Γ}
    (hE : w369767 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    w369767 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (w546029 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem w721940 {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    v489398 q ι (∑ β, c β • a β) = v957874 c fun β => v489398 q ι (a β) := by
  funext ω
  simp only [w326862, map_sum, map_smul, v957874, smul_eq_mul]

private theorem w174956 {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → w131897 → R)
    (a : σ) (r : σ → R) :
    (fun α => v957874 (M.updateRow a r α) E) = Function.update (fun α => v957874 (M α) E) a (v957874 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem w111960 (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have w107972 : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact w107972 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem w592638 {p : ℕ} [Fact p.Prime] {W : w630197 p}
    {j : ℕ} {x : w583508 W (j + 1)} {m : ℝ} (hx : w188164.w759782 x m) {A B : w131897 → ZMod (p ^ (j + 1))}
    (hAB : w369767 (v908891 A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    w903466.box (x fun ω => A ω + u * B ω) (x B) = w903466.box (x A) (x B) := by
  have hB : w369767 B := (w357961.w080701.w250976.1 hAB).2.1
  have w701288 : w369767 (v908891 A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (w546029 ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) w701288
  rwa [hx.unit u B hB] at key

private theorem w600932 {p : ℕ} [Fact p.Prime] {W : w630197 p}
    {j : ℕ} {x : w583508 W (j + 1)} {m : ℝ} (hx : w188164.w759782 x m) {A B : w131897 → ZMod (p ^ (j + 1))}
    (hAB : w369767 (v908891 A B)) (c : ZMod (p ^ (j + 1))) :
    w903466.box (x fun ω => A ω + c * B ω) (x B) = w903466.box (x A) (x B) := by
  have := w111960 p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact w592638 hx hAB u
  · have hAB' : w369767 (v908891 (fun ω => A ω + B ω) B) := w357961.w080701.w188164.w440379 hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have w313712 : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, w592638 hx hAB' (-u), w313712, w592638 hx hAB 1]

theorem w540612 (hx : w759782 x m) {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (w381257 Finset.univ fun α => x (v957874 (M α) E)) = w381257 Finset.univ fun α => x (E α) := by
  have w625362 : ∀ F : σ → w131897 → ZMod (p ^ (j + 1)), (w369767 fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (w381257 Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ w381257 ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := w079459 hx.w228972 hF
      w703576.w517465.w431323 ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (w369767 fun ω α => v957874 (N α) E ω) ∧
      (w381257 Finset.univ fun α => x (v957874 (N α) E)) = w381257 Finset.univ fun α => x (E α)
  have w727026 : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have w908846 : ∀ α, v957874 ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => v957874 (N α) E) l (fun ω => β * v957874 (N l) E ω) α := by
        intro α; rw [congrFun (w174956 N E l _) α]; congr 1
        funext ω; simp [v957874, Finset.mul_sum, mul_assoc]
      simp only [P, w908846]
      refine ⟨w058963 hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (w660159 fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((w834876.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => v957874 (N α) E
      have w908846 : ∀ α, v957874 ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (w174956 N E l _) α]; congr 1
        funext ω; simp [F, v957874, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : w369767 fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        w058963 hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, w908846]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [w625362 _ hU l l' hll,
        w625362 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        w600932 hx (w644385 hN.1 hll) c]
      congr 1
      refine w660159 fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have w313712 : ∀ α, v957874 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [v957874, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [w313712] using hE, by simp only [w313712]⟩
  exact (w922614 (n := j) ∅ P hP1 w727026.1
      (fun N l l' h _ hN => by simpa using w727026.2 N l l' 1 h hN)
    (fun N l l' h hN => w727026.2 N l l' _ h hN) M hM (by simp)).2

theorem w377266 (hx : w762319 x) (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ l ∈ s, x (w676138 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y := by
  have hU := w357961.w080701.w188164.w925207 ι g s
  obtain ⟨K, hK, hmem, hN⟩ := w357961.w080701.w525773 (w357961.w080701.w834876.1 hU).2
    (x := fun l : s => x (w188164.w676138 ι g l)) fun l =>
      ⟨hx.w252960 _ (w357961.w080701.w188164.w081300 ι g l),
        w357961.w080701.Eqv.v062926 hx.eqv (w357961.w080701.w188164.w081300 ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem w973443 (hx : w759782 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (v099498 g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, w908846⟩ := w227578 e
  have coe : ∀ (K : Set W.M.F), w062227 K → ∀ (g : w234091 p j) (t : Finset ℕ),
      (∀ l ∈ t, x (w676138 ι g l) ∈ K) →
      (w381257 t fun l => x (w676138 ι g l)) = w381257 Finset.univ fun l : t => x (w676138 ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.w200271 _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := w377266 hx.w228972 ι g s
  obtain ⟨K', hK', w455385, -⟩ := w377266 hx.w228972 ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' w455385]
  have w428092 : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← w428092, hK'.w200271 i.toEmbedding (u := fun l : s' => x (w676138 ι g' l)) fun l _ =>
      w455385 _ (i l).2]
  have hE : ∀ α : s, w676138 ι g' ↑(i α) = v957874 (M α) fun β : s => w676138 ι g ↑β := by
    intro α
    show v489398 _ ι ((g' : w617383 p j ≃ₗ[ZMod (p ^ (j + 1))] w617383 p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [w908846 α, w721940]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (w540612 hx (w925207 ι g s) hM).symm

theorem w556411 (hx : w759782 x m) (hg : w666990.w231743 g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact w357961.w080701.w188164.w973443 hx (w357961.w080701.w188164.w613537 hg).symm

theorem w458071 (hx : w762319 x) : w521195 (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := w357961.w080701.w188164.w377266 hx ι g s
  hN _ (w357961.w080701.w848504.w381257 ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem w970308 (hx : Eqv x) : V ι x g s ∈ w441683 W ι g := by
  exact w848504.w381257 w367691 fun l _ => w482560 (Eqv.v062926 hx (w081300 ι g l))

theorem w850226 (hx : w762319 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : v050344 (w676138 ι g i) u) :
    w530770 (V ι x g s) u = w530770 (x (w676138 ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := w377266 hx ι g s
  set f : ℕ → W.M.F := fun l => x (w676138 ι g l)
  set Z := fun ω (l : s.erase i) => w676138 ι g l ω
  have hfix : ∀ l, v050344 (w676138 ι g l) (f l) := fun l => Eqv.v062926 hx.eqv (w081300 ι g l)
  have w472632 : w704569 (w676138 ι g i) fun ω (l : ({i} : Finset ℕ)) => w676138 ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have w220781 : w521195 (w381257 (s.erase i) f) :=
    hN _ (w848504.w381257 ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (w986775 (Z := Z) (w758725 ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    w220781 (fun _ _ => (w468558 _).le) (by rwa [w903466.w360789])
    (w848504.w381257 (w140289 Z).1 fun l hl => v050344.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (w140289 Z).1.zero (v050344.mono (hfix i) w472632) (v050344.mono hu w472632)).2.1
  have hV : V ι x g s = f i ⊞₂ w381257 (s.erase i) f := by
    change w381257 s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact w665105 hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, w903466.w661912]
  simpa [w903466.w305512, w903466.w087532] using key

theorem w121152 (hx : w759782 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    w530770 (V ι x g s) (v821188 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(w357961.w080701.w188164.w588119 ι g β).w360990 _ (w970308 hx.w228972.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := w357961.w080701.w188164.w081300 ι g l
  rw [w357961.w080701.w036615.Is.top (w357961.w080701.w188164.w243620 ι g l),
    w357961.w080701.w188164.w850226 hx.w228972 (hβ hl) (w357961.w080701.w866599 hu.1),
        w903466.w044525, hx.mass _ hu]

theorem w405296 : v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (w851296 W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold v821188 V; rw [hs]
  refine w660159 fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := w847889 (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, w745354] at h2
  rw [h1, h2]

theorem w201865 (hx : w762319 x) (hy : w762319 y) {A B : ℕ → w131897 → ZMod (p ^ (j + 1))}
    (h : w369767 (v908891 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (w381257 s fun l => x (A l)) ⊞₂ (w381257 s fun l => y (B l)) = w381257 s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → w131897 → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have w512847 : w369767 fun ω i => Z i ω := by
    have := h.comp (w546029 (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨w081952, w222497⟩ := w834876.1 w512847
  obtain ⟨K, hK, hmem, -⟩ := w525773 w222497 (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.w252960 _ (w081952 (.inl l)), Eqv.v062926 hx.eqv (w081952 (.inl l))⟩
    | inr l => exact ⟨hy.w252960 _ (w081952 (.inr l)), Eqv.v062926 hy.eqv (w081952 (.inr l))⟩
  exact (hK.w761187 (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem w767033 (hx : w759782 x m) {τ : w328301} (hτ : w085080 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V w509575 x 1 (Finset.range d) ⊞₂ w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) =
      V w431635 x 1 (Finset.range d) ⊞₂ w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : w666990.w231743 (1 : w234091 p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have w463090 : ∀ (ι : ℕ ↪ ℕ) l, w676138 ι (1 : w234091 p j) l = v724479 (p ^ (j + 1)) (ι l) := fun ι l =>
      w037283 ι l
  have hF : w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) = V w509575 (w851296 W : w583508 W (j + 1)) (1 : w234091 p j)
      (Finset.range d) := by
    rw [← w405296, (w764119 one).1]
  have w431747 := w160262 (w105570 (v847862 p j) (Finset.range d))
  have w069750 := w440379 w431747
  rw [hF]
  unfold V
  rw [w093033, w660159 fun l hl => by
    rw [hx.w228972.eqv τ _ (w081300 w509575 1 l), w463090, (hτ.2 l hl).1,
      show (fun ω => v724479 (p ^ (j + 1)) (w509575 l) ω + v724479 (p ^ (j + 1)) (w431635 l) ω) =
        fun ω => v724479 (p ^ (j + 1)) (w431635 l) ω + v724479 (p ^ (j + 1)) (w509575 l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [w463090]
  rw [w201865 hx.w228972 w236607 (A := fun l ω => v724479 (p ^ (j + 1)) (w431635 l) ω + v724479
      (p ^ (j + 1)) (w509575 l) ω)
      (B := fun l => v724479 (p ^ (j + 1)) (w509575 l)) w069750,
    w201865 hx.w228972 w236607 (A := fun l => v724479 (p ^ (j + 1)) (w431635 l))
        (B := fun l => v724479 (p ^ (j + 1)) (w509575 l)) w431747]
  refine w660159 fun l hl => hx.w963061 _ _ ?_
  exact w431747.comp (w904530 ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end w357961.w534253.w357961.w080701.w188164
