import P.M99558

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080)

namespace w905731
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def v414455 {A : Type} [Zero A] (x : v995607 dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.v010796

section Fix
variable (s : w816080) {A : Type} [Zero A]

theorem w171544 (β : w036615 dep) (α : ℝ) : v414455 (w816080.w907786 dep β α : v995607 dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [w816080.w907786])⟩

theorem w107037 (β : w036615 dep) : (w816080.w142726 dep s β : w689164 (v995607 dep A)).v783589 v414455 :=
  ⟨w171544 .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem w580641 {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    v414455 (w816080.v036057 dep s ω γ : v995607 dep A) := by
  exact ⟨rfl, by simp [w816080.v036057, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem w819416 (β₀ : w036615 dep) : (w816080.M dep s : w689164 (v995607 dep A)).v783589 v414455 := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold w439130.G.w816080.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (w689164.w681540 ..).2 ⟨w107037 .., List.forall_mem_map.2 fun _ _ => w107037 ..⟩

theorem w810520 (β₀ : w036615 dep) : (w816080.v129527 dep s : w689164 (v995607 dep A)).v783589 v414455 :=
  ⟨w819416 s β₀, (w689164.w103885 ..).2 ⟨w580641 s (l := w036615.v153197 β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => w171544 ..⟩⟩
end Fix

theorem w653180 {R : w913560} {u v : ℕ → ℕ} (h : (v921748.fin u).w712102 R (.fin v)) : (v921748.fin v).w712102 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem w290173 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← w290173 F l]; simp

section w178017
variable {X : w213904} {R : w913560} {τ : ι → ℝ≥0} (W : w671627 dep X R τ) (s : w816080)

theorem w362701 {V : Type} (Y : V → ι → v998482) (x : w689164 (w667447 ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := w689164.w979088 _ _ _

theorem w028810 {V : Type} (Y : V → ι → v998482) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (w816080.M dep s (V := ι → v998482)).eval W.val ⊓
      W.val (w816080.w305471 dep s (Y z) T θ) ⊔ (w816080.v129527 dep s (V := ι → v998482)).eval W.val := rfl

theorem w903259 {V : Type} (Y : V → ι → v998482) (x : w689164 (w667447 ι V)) :
    W.eval s Y x ≤ (w816080.M dep s (V := ι → v998482)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem w030263 (β : w036615 dep) :
    (w816080.M dep s (V := ι → v998482)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold w439130.G.w816080.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (w689164.w940768 W.val).1
      (le_refl ((w689164.v978533 (w816080.w142726 dep s β') (l.map (w816080.w142726 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem w705482 (t : w036615 dep → ℝ≥0) : (w816080.M dep s (V := ι → v998482)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => w030263 W s β

theorem w889984 {z} (hz : v732368 R τ z) {x : w689164 (v995607 dep (ι → v998482))} (hx : x.v783589 v414455) :
    x.eval W.val ∈ W.Tight z := by
  refine w689164.v783589.v132512 _ (W.w698216 z hz) (W.w372948 z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.w071996 ⟨z, σ, t, β⟩ hz hp

theorem w790978 {z : ι → v998482} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (w816080.w305471 dep s z T θ).v010796 :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem w097836 {z : ι → v998482} (hz : v732368 R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (w816080.w305471 dep s z T θ) ∈ W.Tight z :=
  W.w071996 _ hz (w790978 s hl hd θ)

section w529675
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g)
include hu hg

theorem w632924 {S S' : W.𝔏} (h : S ≤ S') : W.w899098 u g S S' ≤ 0 := by
  simpa only [w919496.w644840 h, mul_zero] using W.w101339 u g S S' hu hg

theorem w154226 {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.w899098 u g S₁ S' ≤ W.w899098 u g S₂ S' := by
  linarith [W.w699220 u g S₁ S₂ S' hu hg, w632924 hu hg h]

theorem w197297 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.w899098 u g S S₂ ≤ W.w899098 u g S S₁ := by
  linarith [W.w699220 u g S S₁ S₂ hu hg, w632924 hu hg h]
end w529675

theorem w301638 {V : Type} (Y : V → ι → v998482) (z o : V) {ϖ : ι} (w578199 : dep ϖ = 1) (β₀ : w036615 dep)
    (h0 : v732368 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (v921748.fin u).v364617 R)
    (hd : 0 < (v921748.fin u).depth R) (h2 : 2 * (v921748.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : v732368 R τ (Y z))
    (e : Y z ϖ = w220534 u) :
    W.w899098 u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.w161285.le
  have hϖ : 0 < dep ϖ := by omega
  have w993785 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.w899098 u (g * s.N) (W.val (w816080.w305471 dep s (Y z) {ϖ} θ))
      (W.val (w816080.w305471 dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if w036615.v153197 β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((o097893 dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ w578199 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (o097893 dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = o097893 dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [w028810 W s, w028810 W s, ho]
  have w412504 : ∀ {w}, v732368 R τ w → (w816080.M dep s (V := ι → v998482)).eval W.val ∈ W.Tight w :=
    fun hw => w889984 W hw (w819416 s β₀)
  have w269608 : ∀ {w}, v732368 R τ w → (w816080.v129527 dep s (V := ι → v998482)).eval W.val ∈ W.Tight w :=
    fun hw => w889984 W hw (w810520 s β₀)
  set M := (w816080.M dep s (V := ι → v998482)).eval W.val
  set O := (w816080.v129527 dep s (V := ι → v998482)).eval W.val
  set w746172 := W.val (w816080.w305471 dep s (Y z) {ϖ} θ)
  set Y' := W.val (w816080.w305471 dep s 0 {ϖ} (g + θ))
  have split := W.w315026 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ w746172)
    (W.w372948 _ hz _ (w412504 hz) _ (w097836 W s hz w993785 hϖ θ)) O (w269608 hz)
  have meet := W.w144267 u _ 0 (M ⊓ w746172) hu hG h0 M (w412504 h0) Y' (w097836 W s h0 w993785 hϖ _)
  linarith [w632924 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), w632924 hu hG (inf_le_left : M ⊓ w746172 ≤ M),
    w197297 hu hG (M ⊓ w746172) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    w154226 hu hG (inf_le_right : M ⊓ w746172 ≤ w746172) Y']

theorem v485645 {V : Type} (Y : V → ι → v998482) (z o : V) {ϖ : ι} (w578199 : dep ϖ = 1) (β₀ : w036615 dep)
    (h0 : v732368 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (v921748.fin u).v364617 R)
    (hd : 0 < (v921748.fin u).depth R) (h2 : 2 * (v921748.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : v732368 R τ (Y z))
    (e : Y z ϖ = w220534 u) {S P K : W.𝔏} (w801325 : P ∈ W.Tight 0)
    (w269608 : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (w642604 : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.w899098 u (g * s.N) S K ≤
      (v921748.fin u).depth R * (g * s.N) * (w919496.rel S P + w919496.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.w161285.le
  have con := w301638 W s Y z o w578199 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [w197297 hu hG S w642604, W.w144267 u _ 0 S hu hG h0 P w801325 _ w269608, W.w101339 u _ S P hu hG,
    W.w699220 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.w101339 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end w178017
end w905731

theorem w982700 (X : w213904) : w300987 X := by
  intro R ι _ _ dep τ W s k V Y o small r w713276 w578199 hτ hadm w597482 w740289 hS hK hω w618899 w683248
  have w071616 : ∀ l, 0 < dep l := fun l => (w578199 l).1
  obtain ⟨l₀⟩ := w713276
  have β₀ : w036615 dep := ⟨(l₀, 0), w071616 l₀⟩
  have h0 : v732368 R τ 0 := by rw [← w597482]; exact hadm o
  have hN := s.w161285
  have w951282 : ∀ a : w667447 ι V, a.v364617 k → a.w231743 small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok w660186
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [w905731.w028810 W s]
      exact W.w698216 0 h0 _ (W.w372948 0 h0 _ (w905731.w889984 W h0 (w905731.w819416 s β₀)) _
        (W.w997409 (w816080.w305471 dep s (Y v) T θ) (w740289 v w660186) (w905731.w790978 s hl (w071616 l) θ))) _
        (w905731.w889984 W h0 (w905731.w810520 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have w308160 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact w905731.w889984 W h0 (x := w816080.S dep s (w984794 Y (.c ω γ)))
        ⟨⟨w905731.w819416 s β₀, w905731.w580641 s w308160 (w071616 l) γ⟩, w905731.w810520 s β₀⟩
  have w714283 : ∀ x : w689164 (w667447 ι V), x.v783589 (fun a => a.v364617 k ∧ a.w231743 small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [w905731.w362701 W s Y x]
      exact w689164.v783589.v132512 _ (W.w698216 0 h0) (W.w372948 0 h0) (hx.mono fun a ha => w951282 a ha.1 ha.2)
  obtain ⟨hKc, w053812⟩ := (w689164.w103885 _ _ _).1 hK
  obtain ⟨-, ⟨w811275, w592216⟩, w528902, -⟩ := hKc.1
  have w322938 : r.ω ≠ 0 := fun e => by rw [e] at w592216; norm_num at w592216
  obtain ⟨⟨w864910, w180663⟩, -, -⟩ := hS
  have hz := hadm r.z
  have w014643 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [w905731.w028810 W s]
    exact W.w698216 _ hz _ (W.w372948 _ hz _ (w905731.w889984 W hz (w905731.w819416 s β₀)) _
      (w905731.w097836 W s hz w180663 (w071616 w864910) _)) _ (w905731.w889984 W hz (w905731.w810520 s β₀))
  have hsup := (w689164.w945229 (fun a => W.eval s Y (.atom a)) (x₀ := w689164.atom (w667447.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ w689164.atom (w667447.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [w905731.w362701 W s Y (r.K o)]
    exact hsup.1
  have w019802 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (w036615.v153197 β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (w905731.w903259 W s Y _) (w905731.w903259 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have w821279 : Pairwise fun f f' : Fin r.pl.length =>
      (v921748.fin (w610146 Y r.z r.pl[f].ϖ)).w712102 R (.fin (w610146 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 w683248 i j i.2 j.2 h
    · exact w905731.w653180 (List.pairwise_iff_getElem.1 w683248 j i j.2 i.2 h)
  have L := W.w764300 (κ := Fin r.pl.length) (fun f => w610146 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(w618899 _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (w618899 _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    w821279 hz hω w322938 (mul_nonneg w528902 hN.le) w014643 (w714283 _ hK)
    ((w905731.w903259 W s Y _).trans (w905731.w705482 W s _)) w019802
  have w683356 : ∀ f : Fin r.pl.length, W.w899098 (w610146 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (v921748.fin (w610146 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (w919496.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          w919496.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨w110546, hg, hpos, w112801, w686755, h2⟩ := w618899 _ mem
    have w445687 := w053812 _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = w220534 (w610146 Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have w642604 : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [w905731.w362701 W s Y r.pl[f].P, w905731.w362701 W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact w905731.v485645 W s Y r.z o w110546 β₀ h0 w597482 r.θ w112801 w686755 h2 hg hz e (w714283 _ w445687.1) (w714283 _ w445687.2) w642604
  have L2 := L.trans (Finset.sum_le_sum fun f _ => w683356 f)
  have e1 : ∑ f : Fin r.pl.length, (v921748.fin (w610146 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← w905731.w290173 (fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (v921748.fin (w610146 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (w919496.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          w919496.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g *
        (w919496.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          w919496.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← w905731.w290173 (fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g *
        (w919496.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          w919496.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end w439130.G
