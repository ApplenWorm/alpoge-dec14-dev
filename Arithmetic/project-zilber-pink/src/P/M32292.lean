module

public import P.M35367

public import P.M90316

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w664926)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w441121 w158315 w929056 w418397)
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

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

private theorem w119865 (v : OnePoint (ZMod p)) : w990774 p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [w990774, e] using congrArg (fun f : v954643 p => (f 0, f 1)) h

private theorem w823804 (v : OnePoint (ZMod p)) : w339665 (v489398 p (.refl ℕ) (e p 0))
    (v489398 p (.refl ℕ) (e p 1)) v = v489398 p (.refl ℕ) (w990774 p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [w339665, w990774, w964112, w246463]

omit [W.IsDense] in
private theorem w637384 (D : v873289 W) {a b : w131897 → ZMod p} (h : w369767 (v908891 a b)) :
    ∃ g : w328301, ∀ γ, w485894 p γ → ∀ v, D.w173384 γ (w339665 a b v) =
      g • (D.B (.refl ℕ)).F γ (w990774 p (e p 0) (e p 1) v) := by
  have h0 := w191077.w291054 (ι := .refl ℕ) (w191077.w103506 (p := p))
  obtain ⟨g, ha, hb⟩ :=
    w063112.w058781 h0.1 h.1 (w063112.w664926 h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (w119865 v),
    D.eqv γ hγ g _ (w191077.w651216 (w119865 v)), ← w823804 v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem w403647 (D : v873289 W) {u : W.M.F} (hu : w610132 u) :
    (D.B (.refl ℕ)).w543273 u := by
  refine (D.B _).w095315 (fun d hd => ?_) fun φ hφ => ?_
  · have hf := w191077.w651216 (ι := .refl ℕ) hd
    rw [D.link _ 1 d w191077.w735187 hd, w044525, ((D.w228972 w191077.w735187).w252960 _ hf).w520991
      (((D.eqv 1 w191077.w735187).v062926 hf).w590214 hf.1) hu]
  · obtain ⟨n, hn⟩ := (w191077.w081960 hφ).exists
    rw [show (D.B _).H 1 φ = w191077.w878558 W (.refl ℕ) (Finset.range n) φ from
      D.w909116 _ φ n (w191077.w895865.1 hn) hφ.1, w044525,
      (w191077.w444905 _ φ).w520991 ⟨_, w191077.w913850 _ φ⟩ hu]

section w569116

variable (D : v873289 W) {e e' : w131897 → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : w369767 (v908891 e e')) (hγ : w485894 p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem w891621 : w225675 (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) ^ 2 =
    ∫ μ, (w047797 C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := w637384 D he
  simp only [hg γ hγ, ← w862898]
  rw [← w206583, w446982, w206583, ← D.w470404 (.refl ℕ)]
  exact (w047797 C).choose_spec.2.2 _ _ _ _ w191077.w103506 γ hγ s

theorem w447661 (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    v812354 p C (fun v => D.w173384 (γ + γ') (w339665 e e' v)) s =
      v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s ⊞₂
        v812354 p C (fun v => D.w173384 γ' (w339665 e e' v)) s := by
  obtain ⟨g, hg⟩ := w637384 D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← w862898]
  rw [(D.B _).w544407 w191077.w103506 hγ hγ' h0, w497732]

theorem w621420 : w521195 (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := w637384 D he
  simp only [hg γ hγ, ← w862898]
  refine w521195.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [w158315, w468558]
  have h := ((D.B _).w075728 w191077.w103506 hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [w403647 D hu, (D.B _).w338977.cone.zero]) s).2
  rw [w929056 hC (fun v _ w573381 => ite_eq_right_iff.2 fun h => absurd h w573381),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem w369288 (v : OnePoint (ZMod p)) : v050344 (v908891 e e') (D.w173384 γ (w339665 e e' v)) :=
  ((D.eqv γ hγ).v062926 ((w418397 he v).1.comp (w904530 (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((w418397 he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem w983175 : v050344 (v908891 e e') (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) :=
  (w296129 (v908891 e e')).fib C _ s fun v _ => w369288 D he hγ v

theorem w848934 :
    D.w173384 γ (w339665 e e' s) ⊞₂ D.w173384 γ (w734374 e e' s) = D.w173384 γ e ⊞₂ D.w173384 γ e' := by
  obtain ⟨g, hg⟩ := w637384 D he
  have w573381 := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact w661912 _ _
  | coe t =>
    have h₀ : D.w173384 γ e = _ := (funext fun ω => by simp [w339665] :
      w339665 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ w573381 ((0 : ZMod p) : OnePoint (ZMod p))
    rw [w573381, show D.w173384 γ (w734374 e e' (t : OnePoint (ZMod p))) = _ from w573381 OnePoint.infty, h₀,
      show D.w173384 γ e' = _ from w573381 OnePoint.infty, ← w497732, ← w497732]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![w080701.e p 0, t • w080701.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (w191077.w103506 (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [w990774]
    rw [← (D.B _).w777231 hγ ht (w080701.e p 1), (D.B _).w357752 hγ hind, zero_smul, add_zero]

end w569116

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem w228368.w788873 {D : v873289 W} {E₁ E₂ : w131897 → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : w228368 D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) :
    w080701.w901719 D n γ E₁ ∈ 𝒦 ∧ w080701.w901719 D n γ E₂ ∈ 𝒦 :=
  ⟨h.w901719 hγ 0, h.w901719 hγ 1⟩

def w536684 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def w644145 (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : w131897 → ZMod (p ^ n) :=
  w111980 (w536684 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem w837892 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (w536684 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [w536684]

omit [Fact p.Prime] in
theorem w729585 {R : Type} [CommRing R] (E₁ E₂ : w131897 → R) (s : OnePoint (ZMod p)) :
    v957874 (w536684 R s 0) ![E₁, E₂] = w339665 E₁ E₂ s ∧
      v957874 (w536684 R s 1) ![E₁, E₂] = w734374 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [v957874, w536684, w339665, w734374]

variable (E₁ E₂ : w131897 → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem w058945 {i : ℕ} (hi : i < n + 1) :
    w117678 p i ∘ w644145 E₁ E₂ s = w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) s := by
  rw [w644145, w302150 _ _ hi]
  funext ω
  cases s with
  | infty => simp [w020511, v957874, w536684, w339665, w790421]
  | coe x =>
    simp [w020511, v957874, w536684, w339665, w790421]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem w343518 (i : ℕ) :
    w117678 p i ∘ w734374 E₁ E₂ s = w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) s := by
  cases s <;> rfl

private theorem w045702 : w111980 (w536684 _ s 1) ![E₁, E₂] = w734374 E₁ E₂ s := by
  funext ω
  refine (w510632 (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (w302150 (w536684 _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [w020511, v957874, w536684, w734374, w790421]

theorem w549847 : w933111 ![E₁, E₂] ![w644145 E₁ E₂ s, w734374 E₁ E₂ s] := by
  convert w259813 ![E₁, E₂] (w837892 _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (w045702 E₁ E₂ s).symm]

variable {E₁ E₂} {D : v873289 W} (hE : w369767 (v908891 E₁ E₂))

include hE

theorem w401204 : w369767 (v908891 (w644145 E₁ E₂ s) (w734374 E₁ E₂ s)) :=
  w644385.1 ((w549847 E₁ E₂ s).w405995 (w644385.2 hE))

theorem w024589 {i : ℕ} (hi : i < n + 1) : w369767 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) :=
  (w775807 (w644385.2 hE)).comp (w904530
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun w037897 => ⟨fun a => if a.1 = 0 then w037897.1 else w037897.2, by simp⟩)

theorem w816636 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i))
    (hγ' : ∀ i, w485894 p (γ' i)) {x y : W.M.F} (hx : v050344 (w339665 E₁ E₂ s) x)
    (hy : v050344 (w734374 E₁ E₂ s) y)
    (w733626 : w623087 (w532075 W _ (w339665 E₁ E₂ s)) x (w901719 D _ γ (w339665 E₁ E₂ s)))
    (ny : w623087 (w532075 W _ (w734374 E₁ E₂ s)) y (w901719 D _ γ' (w734374 E₁ E₂ s))) :
    w623087 (w075987 W _ ![E₁, E₂]) (x ⊞₂ y)
      (w901719 D _ γ (w644145 E₁ E₂ s) ⊞₂ w901719 D _ γ' (w734374 E₁ E₂ s)) := by
  have hl := w729585 E₁ E₂ s
  simpa only [w441121, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    w045702, w644145] using w796551 (D := D) (w644385.2 hE)
      (w837892 _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ w733626, hl.2 ▸ ny⟩) hp

theorem w373925 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, w485894 p (δ i)) :
    w901719 D _ δ (w644145 E₁ E₂ s) ⊞₂ w901719 D _ δ (w734374 E₁ E₂ s) =
      w901719 D _ δ E₁ ⊞₂ w901719 D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := w904035 D (w644385.2 hE)
  obtain ⟨K₂, h₂⟩ := w904035 D (w644385.2 (w401204 s hE))
  have hb {F K} (h : w228368 D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.w173384 (δ i) (w117678 p i ∘ F a) ∈ K := h.w173384 (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.w761187 (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((w660159 fun i hi => ?_).trans (h₁.flat.w761187 (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [w058945 E₁ E₂ s (Finset.mem_range.1 hi), w343518]
  exact w848934 D (w024589 hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end w357961.w534253.w357961.w080701
