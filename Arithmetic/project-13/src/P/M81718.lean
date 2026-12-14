import P.M62413
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044)

namespace w803675

variable {p : ℕ} [Fact p.Prime]

theorem w649713 (j : ℕ) (s : w702044 p) :
    (frobeniusEquiv (w702044 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem w686955 (k j : ℕ) (x : v608917 p) :
    ((WittVector.frobenius : v608917 p →+* v608917 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem w100945 {m D j : ℕ} (hj : j ≤ m) {x z : v608917 p}
    (hx : (WittVector.frobenius : v608917 p →+* v608917 p)^[D + m] x = z) :
    w945090 D ((frobeniusEquiv (w702044 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [w945090, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    w686955, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, w649713]

theorem w606020 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : v608917 p) =
    (p : v608917 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem w176953 [NeZero p] (y : v608917 p) : w012146 (w306335 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [w306335] at h0

variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n}
  {V : Bool → w131897 → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → w816164 W.M}

theorem w707292 (hU : w682720 ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × w702044 p)) (y : v608917 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (w287216 (l.map fun q => w506758 L D q.1 (w945090 D q.2)).prod • ξ V
        (w306335 y) a)
      (ξ V (w306335 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using w623087.v419109 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D w731726 w027689
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : v608917 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (w731726.smul _).trans w027689

end w803675

open w803675 in
theorem w250003 : w803675 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → w702044 p := fun j => (frobeniusEquiv (w702044 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := w707292 hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : v608917 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [w606020 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : v608917 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have w614366 : ξ V (w306335 (y + z)) a =
      ξ V (w306335 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : v608917 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (w176953 _) fun _ b => ?_
    cases b
    · simp [w306335]
    · simpa [w306335, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [w614366, ← sum_eq]
  convert hD using 3
  rw [w472139, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, w100945 (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p o : ℕ}

private theorem w729520 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) := by
  have h := (w536483 (ι := ι) (1 : w234091 p o) 2).comp
    (w080701.w546029 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [w523928, w080701.v099498, Equiv.arrowCongr, finTwoEquiv]

private theorem w281114 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => w357546 ι (v663444 k.toNat : w617383 p o)) false
      (w357546 ι (∑ k : Bool, (if k then z else 1) • v663444 k.toNat : w617383 p o)) =
      w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, w357546, w080701.w964112, w080701.w246463]
  cases b <;> simp [w523928, add_comm]

private theorem w505792 (z : ZMod (p ^ (o + 1))) :
    v642264 (v663444 0 + z • v663444 1 : w617383 p o) (o + 1) =
             v657442 (∑ k : Bool, (if k then z else 1) • v663444 k.toNat : w617383 p o) := by
  simp [v642264, v657442, add_comm]

theorem w632240 : w043785 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨w729520 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, w807418⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.w284285 z).map hφ := by
    refine w816164.ext ?_ ?_
    · rw [up]
      change _ = w169362 hφ (X.w284285 z).up
      rw [w248723.w744189, w169362, val _ (.inl (w616680 _ _)), w505792]
      rfl
    · rw [w807418]
      change _ = w169362 hφ (X.w284285 z).w807418
      rw [w248723.w152944, w169362, val _ (.inr (w995239 _ _))]
      rfl
  rw [← hNX, ← w281114 ι z]
  exact hN

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w120953 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) := by
  have h := w080701.w369767.comp (w536483 (ι := ι) (1 : w234091 p o) 2)
    (w080701.w546029 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [w523928, Equiv.arrowCongr, w080701.v099498] <;> rfl

theorem w684080 : w061620 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have w974735 : ((X.w284285 0).map hφ).up = S.G (w868153 U) (o + 1) (o + 1) (w357546 ι (v663444 0 : w617383 p o)) := by
    show w169362 hφ (X.w284285 0).up = _
    rw [X.w744189, zero_smul, add_zero]
    refine (hX _ (.inl (w616680 _ _))).trans ?_
    rw [S.w530185 (w616680 _ _), S.w930692 ok.pf w884232 le_rfl]
  rw [w974735]
  have hE : w369767 fun ω (_ : Unit) => w357546 ι (v663444 0 : w617383 p o) ω :=
    w080701.w369767.comp (w308142 w884232) (w080701.w546029 (Equiv.funUnique Unit _).symm)
  have w329077 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 β ω) =
      fun _ => w357546 ι (v663444 0 : w617383 p o) := by
    funext α ω
    simp [w523928]
  have hframe : w012146 (1 : Matrix Unit Unit (v608917 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have w275348 := hξ.2.pull (A := Unit) (σ := Unit)
    (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (w120953 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun w329077 α) ω]; exact hE) hframe
  have w908846 : (1 : Matrix Unit Unit (v608917 p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → v608917 p) = w306335 0 := by
    ext _ b
    cases b <;> simp [w306335]
  have hbase : ξ (fun _ : Unit => w357546 ι (v663444 0 : w617383 p o)) (1 : Matrix Unit Unit (v608917 p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (w868153 U) (o + 1) (o + 1) (w357546 ι (v663444 0 : w617383 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.w092956 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → w131897 → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (v608917 p)) (Pi.single ((), Fin.last o) 1)) w329077.symm).trans
        (w275348.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (v608917 p) =>
    ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) w908846

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

section Blocks
open w357961.w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Dg : v873289 W} [W.IsDense] (S : w911996 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : v364617 p (w868153 U) lam)
include ok

private theorem w518605 {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m}
    (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.w966821 (w868153 U) lam ι (v642264 a i) =
        S.G (w868153 U) (m + 1) i (w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

private theorem w299696 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : w943200 p m}
    {N' : w943200 p m'}
    (hN : w480725 N) (hN' : w480725 N') : w530770 (S.w966821 (w868153 U) lam ι N) (S.w966821 (w868153 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.w563457 ok hN
  let ⟨_, _, w937026⟩ := S.w563457 ok hN'
  w080701.w450247 (w689074 h _ _ _ _) (S.w563457 ok hN).1 on w937026

variable [NeZero p]

private theorem w098630 {m n : ℕ} (hm : m < n) {L : w131897 → ZMod (p ^ n)}
    (hL : w369767 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (w868153 U) (m + 1) (i + 1) (w080701.v040221 p (m + 1) ∘ L) =
      S.v248192 (w868153 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.w092956 ok.pf hL, ← S.w122130 (Nat.succ_le_succ hi) hm]

private def w725167 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → w131897 → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : w369767 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : w080701.w328301)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, w205776 g (w080701.v724479 (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        w080701.v040221 p (j β + 1) ∘ E (β, b))
    (Ω : σ → w322504.{0} (w702044 p)) (X : ∀ β, w248723 (j β) (Ω β) (w025060 p (w868153 U) (w868153 U)))
    (φ : ∀ β, (Ω β).tov747052.Hom W.M.tov747052) (hφ : ∀ β, w322504.w289513 (φ β))
    (e : ∀ β N, w480725 N → w322504.w842033 (φ β) (hφ β Unit) ((X β).ζ N) = S.w966821 (w868153 U) lam (ι β) N) :
    v741353 (S.v248192 (w868153 U) n) (w025060 p (w868153 U) (w868153 U)) j E :=
  have val : ∀ β N, w480725 N → w322504.w842033 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.w610832 g)) Unit)
      ((X β).ζ N) =
      g • S.w966821 (w868153 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), w553964 := fun β => (hφ β).comp (W.w610832 g)
    w775305 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', w446982]
      exact w299696 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    w166783 := fun β y i hi => by
      rw [val β _ (.inl (w616680 _ _)), w518605 S ok _ g (w070819 _) (Nat.succ_le_succ hi),
        ← w098630 S ok (hj β) (w817473 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [w357546, w964112, w246463, w037283, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        w080701.w315292 (hj β), w080701.w574632 (hj β), Z, X]
    w919275 := fun β i hi => by
      rw [val β _ (.inl (w616680 _ _)), w518605 S ok _ g w470982 (Nat.succ_le_succ hi),
        ← w098630 S ok (hj β) (w816477 hE β) hi, w357546, w037283, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem w176953 (z : v608917 p) : w012146 (w306335 z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [w306335] at this

private theorem w431916 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : v608917 p) :
    w012146 (w442346 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [w442346] at this

private def v918387 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem w959465 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : v608917 p) :
    w306335 z * (v918387 β).map (Int.cast : ℤ → v608917 p) = w442346 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, w306335, w442346, v918387, h]

private theorem w594032 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → w131897 → ZMod q)
    (b : Bool) (ω : w131897) : ∑ α, ((v918387 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [v918387]

end Action

theorem w216673 : w770545 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree w572015 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := w731748 hj hE
  choose Ω X φ hφ e using fun β => S.w308583 hU hI ok (j β) (ι β)
  refine ⟨w725167 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨w005195, w474137⟩ := full (j β)
  obtain ⟨c, hc⟩ := w572015 (j β) w005195 (ι β) (Ω β) (X β) (φ β) (hφ β) w474137 (e β) z
  have w512847 : w369767 fun ω α => w080701.v040221 p (j β + 1) (E α ω) := w095198 hE fun _ => hj β
  have w286148 : w369767 fun ω b => w080701.v040221 p (j β + 1) (E (β, b) ω) :=
    w512847.comp (w080701.w904530 (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have w290885 : ∀ b ω, w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b
      (g.1.symm ω) =
      w080701.v040221 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [w523928, w357546, w080701.w037283] using this
  have hV0 : w369767 fun ω b => w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β)))
      (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b ω := by
    convert w286148.w205776 g⁻¹ using 1
    funext ω b
    simp [← w290885, Equiv.Perm.inv_def]
  have rhs : ξ E (w442346 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • w005195 (w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0) (w306335 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (w442346 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = w005195 (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) (w442346 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ w005195 hξ w474137 E (w442346 β z) hE (w431916 β z) trivial).symm
      _ = w005195 (fun α ω => w080701.v040221 p (j β + 1) (E α ω))
          (w306335 z * (v918387 β).map (Int.cast : ℤ → v608917 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [w959465]
      _ = w005195 (fun b ω => ∑ α, ((v918387 β b α : ℤ) : ZMod (p ^ (j β + 1))) * w080701.v040221 p (j β + 1)
          (E α ω))
          (w306335 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (w474137.2.pull _ _ _ _ w512847
              (by convert w286148 using 1; funext ω b; exact w594032 β
                    (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) b ω) (w176953 z)).symm
      _ = w005195 (fun b => w205776 g (w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β)))
          (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b))
          (w306335 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (w594032 β (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) b ω).trans
              (w290885 b ω).symm
      _ = _ := (w474137.2.w163620 _ _ _ g hV0 (w176953 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have w305471 := (w088271 (W.w610832 g)).2 (hD x hx)
  rw [w166058 (W.w610832 g), w698757 _ _ (W.w610832 g)] at w305471
  beta_reduce
  rw [rhs]
  exact w305471

end w439130.w906888.w565755

end

end
