module

public import P.M88912
public import P.M58202
public import P.M96762
public import P.M76533
public import P.M27881
public import P.M65867
public import P.M07926
public import P.M92575
public import P.M10674
public import P.M00706
public import P.M27058
public import P.M85227
public import P.M93186
public import P.M79179
public import P.M88747
public import P.M28661
public import P.M75316

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w057482

variable {p m : ℕ}

theorem w935982 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → w617383 p m) :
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
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, v663444, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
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

theorem w451860 (S : w911996 D) {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : w617383 p m} (hu : w820074 u) :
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
  have extend_apply : ∀ k, Function.extend (w585325 A) (fun k => ι (i k)) id (w585325 A k) = ι (i k) :=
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
  have w817535 : ∀ k, σ (w080701.v558972 (p ^ (m + 1)) (w585325 A k)) = w080701.v558972 (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [w097013 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, w994600, happ, w399197⟩ := w820164 σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T w940100
  let h : w080701.w328301 := ⟨h₀, ⟨T, w994600⟩⟩
  have w329077 : ∀ k, w080701.w205776 h (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) = w357546 ι (v663444 (i k)) := by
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
  have hg1 : v481252 g (hyp 1 0) = hyp 1 0 := w064546 (w183047 l) (by rw [w220329]; exact w131276 c)
  have w512847 : ∀ k, w080701.w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) =
      Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l (w357546 ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [w959185 hv', Function.update_self, w365541]
    · rw [w660294 v' ((w585325 A).injective.ne hk), Function.update_of_ne hk, w329077 k]
  have w336062 : w080701.w369767 (fun ω α => Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l (w357546 ι v) α ω) := by
    have := (w080701.w188164.w029197 (Function.Embedding.refl ℕ) g (w585325 A)).w205776 h
    convert this using 1
    funext ω α
    rw [← w512847 α]
    rfl
  refine ⟨w054315 R h g (w585325 A l), ⟨w990904 p W D S U lam m hU hI ok R _ h g l w336062 hg0 hg1 w512847,
    w493637 w072237 move p W D S U lam m hU hI ok R _ h g l w336062 hg0 hg1 w512847⟩, ?_, ?_⟩
  · change h • w169362 R.hφ (R.X.a g • (R.X.w110838 (w585325 A l)).up) = _
    rw [w248723.w778701, R.X.w217645 g (.inl (Submodule.fg_span_singleton _)), v657442, w002690, Set.image_singleton,
      w959185 hv', R.val _ (.inl (Submodule.fg_span_singleton _)), w451860 S ok.pf lam _ (w616397 hv'),
      w451860 S ok.pf lam _ (w616397 w573381), (S.w907751 ok.pf le_rfl).eqv h _ (w308142 (w616397 hv')), w365541]
  · change h • w169362 R.hφ (R.X.a g • (R.X.w110838 (w585325 A l)).w807418) = _
    have hneg : h • w080701.w457746 W {w573943 p m (Function.Embedding.refl ℕ) (w585325 A l)} =
        w080701.w457746 W {w573943 p m ι (i l)} := by
      have e := w080701.w036615.w787614 (W := W) (B := ⟨h, {w573943 p m (Function.Embedding.refl ℕ) (w585325 A l)}⟩)
        (B' := w080701.w036615.v114596 {w573943 p m ι (i l)}) (by
          show v973332.move h₀ (v187697 _) = v973332.move (1 : Equiv.Perm w131897) (v187697 _)
          rw [(w399197 _).2, Finset.image_singleton, v973332.w194015]
          exact congrArg (fun n => v187697 ({n} : Finset v642603)) (w817535 l))
      simpa [w080701.w036615.v480196, w080701.w036615.v114596] using e
    rw [w248723.w198644, R.X.w217645 g (.inr (w995239 1 _)), w781496, R.val _ (.inr (w995239 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (w585325 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, w080701.w497732, smul_comm h lam,
      (S.w994413 ok.pf lam (m + 1)).eqv h _ (w308142 w884232), w329077 l, hneg]

end w920300.w296662.w565755
