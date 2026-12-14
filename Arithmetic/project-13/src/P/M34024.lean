import P.M78471

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w512938

theorem w113535 {K : Type} [Field K] {M : w322504.{0} K} (N : w816164 M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.w746031 (u α)) : N.w746031 (w080701.w381257 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.w746031 (u α)) → N.w746031 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.w224517.w426290 N.w224517.w472739 0
    | cons a l ih =>
      intro hl
      exact N.w224517.w867545 (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem w886587 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    w735106 (Finsupp.single a 1) (v642264 (v663444 c : w617383 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => v642264 (v663444 c : w617383 p m) i ⊓ w796965 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Dg : v873289 W} [W.IsDense] (S : w911996 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : v364617 p (w868153 U) lam)
include ok

private theorem w518605 {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m}
    (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.w966821 (w868153 U) lam ι (v642264 a i) =
        S.G (w868153 U) (m + 1) i (w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

end w512938

open w512938 in
theorem w039581 : w512938 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ w994600 a
  refine w113535 _ _ _ fun k _ => w113535 _ _ _ fun j _ =>
      (w054315 R h g (w585325 A l)).w224517.w426290 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (w868153 U) (m + 1) ((j : ℕ) + 1) (Z k) = w322504.w842033 _ ((R.hφ.comp (W.w610832 h)) Unit)
      (R.X.act.w392085 g (R.X.ζ (v642264 (v663444 (w585325 A k)) ((j : ℕ) + 1)))) := by
    rw [← w994600 k, ← w518605 S ok _ h (w601781 g _) hj, ← R.val _ (.inl (w616680 _ _)),
      R.X.w163620 g _ (.inl (w616680 _ _)), w295315]
    rfl
  rw [e]
  refine (w080701.w391645 _ _).2 ((w080701.w391645 _ _).2 ?_)
  exact R.X.w834862 (.inl (w616680 _ _)) (w886587 _ _ _)

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w270200

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

theorem w326598 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531)
    (a : ℕ) :
    (w054315 R h 1 a).up = h • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ)
        (v657442 (v663444 a : w617383 p m)) := by
  have one : w169362 (R.X.act.w880008 1) (R.X.w110838 a).up = (R.X.w110838 a).up :=
      w560912.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← w248723.w778701, ← one]
  exact w560912.ext (funext fun _ => rfl)

theorem w131691 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531)
    (a : ℕ) :
    (w054315 R h 1 a).w807418 = h • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : w234091 p m) a) := by
  have one : w169362 (R.X.act.w880008 1) (R.X.w110838 a).w807418 = (R.X.w110838 a).w807418 :=
      w560912.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (w995239 1 a)), ← w248723.w198644, ← one]
  exact w560912.ext (funext fun _ => rfl)

theorem w876647 [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    w080701.w964890 {w573943 p m ι a} (S.w966821 γ lam ι (v657442 (v663444 a : w617383 p m))) := by
  rw [S.w530185 (Submodule.fg_span_singleton _)]
  refine (S.w342499 hγ (Submodule.fg_span_singleton _)).2.1.w658189 fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show w357546 ι v.1 ω = w357546 ι v.1 ω'
  rw [← hc, w357546, w080701.w246463]
  exact congrArg (c * ·) (w108994 (Finset.mem_singleton_self _) e)

theorem w577288 {X : Type} [MulAction w080701.w328301 X] {y : X} {n : v642603}
    (hy : w080701.w964890 {n} y)
    (σ : Equiv.Perm v642603) (g : w080701.w328301)
    (hg : ∀ I : Finset v642603, v973332.move g.1 (w253013 I) = w253013 (I.image σ) ∧
      v973332.move g.1 (v187697 I) = v187697 (I.image σ)) :
    w080701.w964890 {σ n} (g • y) := by
  have hB : (w080701.w036615.mk g {n}).w662836 (g • y) := by
    show w080701.w964890 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (w080701.w036615.w381547 (B := ⟨g, {n}⟩) (B' := w080701.w036615.v114596 {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [w080701.w036615.w662836, w080701.w036615.v114596] using this
  · show v973332.move g.1 (w253013 {n}) = v973332.move (1 : w080701.w328301).1 (w253013 {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show v973332.move g.1 (v187697 {n}) = v973332.move (1 : w080701.w328301).1 (v187697 {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end w270200

open w270200 in
theorem w232082 : w270200 := by
  intro cs w517237 w420966 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' w512847 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → w080701.w131897 → ZMod (p ^ (m + 1)) := fun l => w357546 ι (v663444 l : w617383 p m)
  obtain ⟨I, hI⟩ := (v735729 m Z).2
  obtain ⟨I', hI'⟩ := (v735729 m Z').2
  set M := (I ∪ I').sup (fun n : v642603 => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have w278090 : ∀ b, w080701.v558972 (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : v642603 => n.2) hb
    simp only [w080701.v558972, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (w585325 A) F
  have w547944 : Function.Injective t := by
    have low : ∀ x, w585325 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((w585325 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := w585325 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : v642603 → v642603 := fun n => (n.1, τ n.2)
  let I₀ : Finset v642603 := Finset.univ.image fun k => w080701.v558972 (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [w547944 this]
  obtain ⟨σ, S₀, keep, w996077, fix⟩ := w225091.w192523 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (w080701.v558972 (p ^ (m + 1)) (c k)) = w080701.v558972 (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [w996077 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, w727026⟩ := w820164 σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : w080701.w328301 := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, w080701.w205776 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show w357546 ι (v663444 (c k)) (g₀.symm ω) = w357546 ι (v663444 (t k)) ω
    simp only [w357546, v663444, w080701.w037283]
    show (((g₀.symm ω (w080701.v558972 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (w080701.v558972 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (w080701.v558972 (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → w080701.w131897 → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have w242461 : ∀ {J : Finset v642603} {g : w080701.w328301}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, w080701.w205776 g (V b) = V b := fun w513829 sub b =>
    w080701.Renaming.w238273 w513829 (Finset.disjoint_singleton_right.2 fun h => w278090 b (sub h))
      (w108994 (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1))), w080701.w369767 (fun ω α => Y α ω) →
      (∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) →
      ∀ k, w080701.w205776 (v735729 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show w080701.w205776 (v735729 m Y) (w080701.w205776 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have w405995 : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1))), w080701.w369767 (fun ω α => Y α ω) →
      (∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) →
          w080701.w369767 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (w080701.w188164.w029197 ι (1 : w234091 p m) c).w205776 (v735729 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1)))
      (hY : w080701.w369767 (fun ω α => Y α ω))
      (hc : ∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) (b : B),
      w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Y V) (.inr b)
        (w054315 R (v735729 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨w420966 p W D S U lam m hU hUI ok R (Sum.elim Y V) (v735729 m Y * π) 1 (.inr b) (w405995 Y hY hc) rfl
             (w129485 _)
             (carry Y hY hc),
      tm cs w517237 p W D S U lam m hU hUI ok R (Sum.elim Y V) (v735729 m Y * π) 1 (.inr b)
          (w405995 Y hY hc) rfl (w129485 _)
        (carry Y hY hc)⟩
  have hV := w242461 hI Finset.subset_union_left
  have hV' := w242461 hI' Finset.subset_union_right
  refine ⟨V, w405995 Z w512847 hV, w405995 Z' hZ' hV', fun b => ⟨_, level Z w512847 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset v642603} {g : w080701.w328301}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      w080701.w964890 {w080701.v558972 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g w513829 sub y hy
    rw [mul_smul]
    refine w577288 hy σ π w727026 g J w513829
        (Finset.disjoint_singleton_left.2 fun h => w278090 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := w876647 S ok.pf lam ι m (c (.inr b))
  have w807418 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine w816164.ext ?_ ?_
  · rw [w326598, w326598, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [w131691, w131691, move hI Finset.subset_union_left w807418,
        move hI' Finset.subset_union_right w807418]

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w057482

variable {p m : ℕ}

theorem w935982 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → w617383 p m) :
    w357546 ι (∑ k, c k • u k) = fun ω => ∑ k, c k * w357546 ι (u k) ω := by
  funext ω
  let L : w617383 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => w357546 ι a ω
      map_add' := fun a b => congrFun (w080701.w964112 ι a b) ω
      map_smul' := fun r a => congrFun (w080701.w246463 ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem w183047 {A : Type} [Fintype A] (k : A) : w585325 A k ≠ 0 := by
  simp [w585325]

theorem w249183 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • v663444 (j k') : w617383 p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, v663444, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem w131276 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • v663444 (w585325 A k) : w617383 p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (w183047 k).symm]

theorem w660294 {a b : ℕ} (u : w617383 p m) (h : b ≠ a) : (w519805 a u).1 (v663444 b) = v663444 b := by
  rw [w892202]
  simp [h]

theorem w959185 {a : ℕ} {u : w617383 p m} (h : u a = 1) : (w519805 a u).1 (v663444 a) = u := by
  rw [w892202]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem w781496 (a : ℕ) (u : w617383 p m) : v481252 (w519805 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [v481252, Submodule.mem_map, w705900]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((w519805 a u).1 x) a = 0
    rw [w892202]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (w519805 a u).1 w = w; rw [w892202, hw, zero_smul, add_zero]⟩

theorem w064546 {a : ℕ} {u : w617383 p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    v481252 (w519805 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [v481252, Submodule.mem_map, w705900]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((w519805 a u).1 x) 0 = 0
    rw [w892202]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(w519805 a (-u)).1 w, ?_, ?_⟩
    · rw [w892202]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (w519805 a u).1 ((w519805 a (-u)).1 w) = w
      rw [w892202, w892202]
      simp

variable [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w451860 (S : w911996 D) {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : w617383 p m}
    (hu : w820074 u) :
    S.w966821 γ lam ι (v657442 u) = S.G γ (m + 1) (m + 1) (w357546 ι u) := by
  rw [show v657442 u = v642264 u (m + 1) from (w103036 u).symm, S.w530185 (w616680 _ _), S.w930692 hγ hu le_rfl]

end w057482

open w057482 in
theorem w311178 : w057482 := by
  intro w072237 move w990904 w493637 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : w617383 p m := ∑ k, c k • v663444 (i k) with w624778
  set v' : w617383 p m := ∑ k, c k • v663444 (w585325 A k) with w220329
  have w573381 : v (i l) = 1 := by rw [w624778, w249183, hc]
  have hv' : v' (w585325 A l) = 1 := by rw [w220329, w249183, hc]
  have extend_apply : ∀ k, Function.extend (w585325 A) (fun k => ι (i k)) id (w585325 A k) =
      ι (i k) :=
    fun k => (w585325 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : v642603 => (n.1, Function.extend (w585325 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => w080701.v558972 (p ^ (m + 1)) (w585325 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [w080701.v558972, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, w097013, w940100⟩ := w225091.w192523 _ _ inj fun _ _ => rfl
  have w817535 : ∀ k, σ (w080701.v558972 (p ^ (m + 1)) (w585325 A k)) =
      w080701.v558972 (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [w097013 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, w994600, happ, w399197⟩ := w820164 σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T w940100
  let h : w080701.w328301 := ⟨h₀, ⟨T, w994600⟩⟩
  have w329077 : ∀ k, w080701.w205776 h (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) =
      w357546 ι (v663444 (i k)) := by
    intro k
    funext ω
    simp only [w357546, v663444, w080701.w037283, w080701.w205776, Function.comp_apply, w080701.v724479,
      Function.Embedding.refl_apply]
    rw [← w817535 k, ← happ (h₀.symm ω)]
    simp
  have w365541 : w080701.w205776 h (w357546 (Function.Embedding.refl ℕ) v') = w357546 ι v := by
    rw [w220329, w624778, w935982, w935982]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← w329077 k]
    rfl
  set g : w234091 p m := w519805 (w585325 A l) v'
  have hg0 : g.1 (v663444 0) = v663444 0 := w660294 v' (w183047 l).symm
  have hg1 : v481252 g (hyp 1 0) = hyp 1 0 :=
      w064546 (w183047 l) (by rw [w220329]; exact w131276 c)
  have w512847 : ∀ k, w080701.w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) =
      Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l (w357546 ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [w959185 hv', Function.update_self, w365541]
    · rw [w660294 v' ((w585325 A).injective.ne hk), Function.update_of_ne hk, w329077 k]
  have w336062 : w080701.w369767 (fun ω α => Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l
      (w357546 ι v) α ω) := by
    have := (w080701.w188164.w029197 (Function.Embedding.refl ℕ) g (w585325 A)).w205776 h
    convert this using 1
    funext ω α
    rw [← w512847 α]
    rfl
  refine ⟨w054315 R h g (w585325 A l), ⟨w990904 p W D S U lam m hU hI ok R _ h g l w336062 hg0 hg1 w512847,
    w493637 w072237 move p W D S U lam m hU hI ok R _ h g l w336062 hg0 hg1 w512847⟩, ?_, ?_⟩
  · change h • w169362 R.hφ (R.X.a g • (R.X.w110838 (w585325 A l)).up) = _
    rw [w248723.w778701, R.X.w217645 g (.inl (Submodule.fg_span_singleton _)), v657442, w002690,
        Set.image_singleton,
      w959185 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          w451860 S ok.pf lam _ (w616397 hv'),
      w451860 S ok.pf lam _ (w616397 w573381),
          (S.w907751 ok.pf le_rfl).eqv h _ (w308142 (w616397 hv')), w365541]
  · change h • w169362 R.hφ (R.X.a g • (R.X.w110838 (w585325 A l)).w807418) = _
    have hneg : h • w080701.w457746 W {w573943 p m (Function.Embedding.refl ℕ) (w585325 A l)} =
        w080701.w457746 W {w573943 p m ι (i l)} := by
      have e := w080701.w036615.w787614 (W := W)
          (B := ⟨h, {w573943 p m (Function.Embedding.refl ℕ) (w585325 A l)}⟩)
        (B' := w080701.w036615.v114596 {w573943 p m ι (i l)}) (by
          show v973332.move h₀ (v187697 _) = v973332.move (1 : Equiv.Perm w131897) (v187697 _)
          rw [(w399197 _).2, Finset.image_singleton, v973332.w194015]
          exact congrArg (fun n => v187697 ({n} : Finset v642603)) (w817535 l))
      simpa [w080701.w036615.v480196, w080701.w036615.v114596] using e
    rw [w248723.w198644, R.X.w217645 g (.inr (w995239 1 _)), w781496,
        R.val _ (.inr (w995239 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (w585325 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, w080701.w497732, smul_comm h lam,
      (S.w994413 ok.pf lam (m + 1)).eqv h _ (w308142 w884232), w329077 l, hneg]

end w439130.w906888.w565755

end

end
