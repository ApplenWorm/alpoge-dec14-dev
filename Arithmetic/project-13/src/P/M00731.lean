import P.M84916
import P.M62620

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)
open Matrix

namespace w920868

variable {p : ℕ} [Fact p.Prime]

def w946033 {B : Type} [Fintype B] (ν : B → ℕ) (x : B → v608917 p) : w844553 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def w746031 {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (w844553 p))
    (M : Matrix B B (v608917 p)) : Prop :=
  ∀ x : B → v608917 p, w946033 ν x ∈ C → w946033 ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem w047822 (hν : ν.Injective) (x : B → v608917 p) (b : B) : w946033 ν x (ν b) = x b := by
  rw [w946033, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem w734000 (x : B → v608917 p) {l : ℕ} (hl : l ∉ Set.range ν) : w946033 ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem w895374 (x : B → v608917 p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : w946033 ν x l = 0 :=
  w734000 x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem w374663 (hν : ν.Injective) {w : w844553 p} {x : B → v608917 p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = w946033 ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, w047822 hν]
  · rw [h' l hl, w734000 x hl]

theorem w911845 {m : ℕ} (a : w617383 p m) (l : ℕ) : w018176 a l = ((a l).val : v608917 p) := by
  simp [w018176]

theorem w679868 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    w018176 (Finsupp.single l c) = Finsupp.single l (c.val : v608917 p) := by
  ext k
  rw [w911845]
  by_cases h : l = k <;> simp [h]

theorem w852728 {m : ℕ} (l : ℕ) : w018176 (v663444 l : w617383 p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [w679868, ZMod.val_one, Nat.cast_one]

theorem w055473 {m : ℕ} (j : ℕ) (u : w617383 p m) (w : w844553 p) :
    w988010 (w519805 j u) w = w + w j • w018176 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, w018176 ((w519805 j u).1 (v663444 l)) =
      Finsupp.single l 1 + if l = j then w018176 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [w586894, ↓reduceIte]
      ext k
      rw [w911845, Finsupp.add_apply, Finsupp.add_apply, w911845]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [w371780 u hl, hl, ↓reduceIte, add_zero, w852728]
  unfold w988010
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem w515440 {m : ℕ} (c : ℤ) :
    (p : v608917 p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) - (c : v608917 p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (v608917 p)).map_dvd h

omit [Fact p.Prime] in
theorem w105072 {m j f : ℕ} {u : w617383 p m} (hu : u f = 0) : v481252 (w519805 j u) (hyp 1 f) = hyp 1 f :=
  w454582 fun v => by
    rw [w705900, w705900, w892202, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem w659912 [DecidableEq B] (a b : B) (c : v608917 p) (x : B → v608917 p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (w844553 p)}

theorem w224188 (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.v341837 (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (v608917 p)} (hgh : ∀ a b, (p : v608917 p) ^ (m + 1) ∣ g a b - h a b)
    (hg : w746031 ν C g) :
    w746031 ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => w895374 _ (hF f hf))
    (fun f hf => w895374 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [w047822 hν, w047822 hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [w734000 _ hl, w734000 _ hl, sub_zero]
    exact dvd_zero _

theorem w013251 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.v341837 (m + 1) v' → v' ∈ C)
    (w399197 : ∀ (g : w234091 p m) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (v663444 f) = v663444 f ∧ v481252 g (hyp 1 f) = hyp 1 f) → w988010 g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : w746031 ν C (transvection a b (c : v608917 p)) := by
  intro x hx
  have w713276 : ν a ≠ ν b := hν.ne hab
  have w307406 : ∀ f ∈ F, w946033 ν x f = 0 := fun f hf => w895374 _ (hF f hf)
  have hm := w399197 (w519805 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx w307406 fun f hf =>
    ⟨w371780 _ (hF f hf b).symm, w105072 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [w055473, Finsupp.erase_single_ne w713276.symm, w679868, w047822 hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => w895374 _ (hF f hf))
      fun l => ?_
  · simp [w307406 f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [w047822 hν, w659912, Finsupp.add_apply, w047822 hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : v608917 p),
          ← mul_sub]
        exact (w515440 c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, w734000 _ hl, w734000 _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem w211991 [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (w269974 : ∀ (a : ℕ) (t : (w702044 p)ˣ) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : w702044 p) * v a) ∈ C) (a : B) (t : (w702044 p)ˣ) :
    w746031 ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : w702044 p)))) := by
  intro x hx
  have hs := w269974 (ν a) t _ hx (fun f hf => w895374 _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine w374663 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, w047822 hν, w047822 hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, w734000 _ hl]

end w920868

open w920868 in
theorem w922798 : w920868 := by
  intro w565702 w807590 p _ m F C hint hcong w399197 w269974 v w573381 w498977
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have w000881 : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ w000881)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ w000881)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (w498977 _ hf)
  let w : Matrix Unit v.support (v608917 p) := fun _ l => v l
  have hw : w012146 w := by
    obtain ⟨w702372, w308160⟩ := w573381
    rw [w012146, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨w702372, Finsupp.mem_support_iff.2 w308160.ne_zero⟩
    exact (w308160.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, w908846⟩ := w807590 p v.support Unit w hw
  have hQ := (w565702 p (m + 1) (Option v.support) (w746031 ν C)
    (fun a b c hab => w013251 hν hF hcong w399197 hab c)
        (fun a t => w211991 hν hF w269974 a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => w224188 hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : w946033 ν (Pi.single r 1) ∈ C := by
    have hmem := hint (v663444 (ν r)) ⟨w598421 p m 0 (ν r), by simp [w080701.v099498, w860378]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [w852728] at hmem
    convert hmem using 1
    symm
    refine w374663 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine w374663 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, w000881, r, (w908846 ()).1]
    · simp [ν, r, (w908846 ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end w439130.w906888.w565755.v084879

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w929464

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def w383697 {M : w322504.{0} (w702044 p)} (L : w617383 p m → w816164 M) (D : ℕ) : w617383 p m → List (w617383 p m × w702044 p) →
    (v879065 M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then w383697 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * w383697 L D
          (v + l.1) u

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w729154 (D : ℕ) (v : w617383 p m) (u : List (w617383 p m × w702044 p)) : X.v034202 D v u =
    w383697 X.v836415 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [w248723.v034202, w383697, ih]

theorem w964493 {M M' : w322504.{0} (w702044 p)} {Φ : M.tov747052.Hom M'.tov747052} (hΦ : w322504.w289513 Φ)
    (L : w617383 p m → w816164 M)
    (D : ℕ) (v : w617383 p m) (u : List (w617383 p m × w702044 p)) :
    Units.map (w520144 Φ).toMonoidHom (w383697 L D v u) = w383697 (fun w => w816164.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [w383697]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, w816164.w383202, w816164.w383202, ih]

theorem w182584 {M : w322504.{0} (w702044 p)} (L L' : w617383 p m → w816164 M) (g : w234091 p m)
    (P : AddSubmonoid (w617383 p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (w617383 p m × w702044 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, w383697 L D v u = w383697 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v w573381
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem w573381 (hu l List.mem_cons_self)
    simp only [List.map_cons, w383697]
    split_ifs
    · exact ih v w573381
    · rw [hL v w573381, hL _ hl, ih _ hl, map_add]

theorem w399916 (g : w234091 p m) (u : List (w617383 p m × w702044 p)) : v764731 (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (v764731 u) := by
  rw [v764731, v764731, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem w185185 {P : AddSubmonoid (w617383 p m)} {u : List (w617383 p m × w702044 p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    v764731 u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem w465138 (D : ℕ) (u : List (w617383 p m × w702044 p)) : X.w857491 D u =
    w287216 (X.v034202 D 0 u) • (X.v836415 (v764731 u)).up := by
  have h := X.w909045 D 0 u
  rwa [w222168, map_one, one_smul, zero_add] at h

theorem w703080 {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (hΦ : w322504.w289513 Φ) (D : ℕ)
    (u : List (w617383 p m × w702044 p)) :
    w169362 hΦ (X.w857491 D u) = w287216 (w383697 (fun w => w816164.map hΦ (X.v836415 w)) D 0 u) •
        (w816164.map hΦ (X.v836415 (v764731 u))).up := by
  rw [w465138, w166058, w729154, w964493]
  rfl

theorem w195504 {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (hΦ : w322504.w289513 Φ) (g : w234091 p m)
    (x : Ω.F) :
    w169362 hΦ (X.a g • x) = w169362 ((X.act.w880008 g).comp hΦ) x :=
  w560912.ext (funext fun _ => rfl)

theorem w023657 {M M' M'' : w322504.{0} (w702044 p)} {Φ : M.tov747052.Hom M'.tov747052} {Ψ : M'.tov747052.Hom M''.tov747052}
    (hΦ : w322504.w289513 Φ) (hΨ : w322504.w289513 Ψ) (x : M.F) : w169362 (hΦ.comp hΨ) x =
        w169362 hΨ (w169362 hΦ x) :=
  w560912.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem w072408 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {w : w617383 p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have w308160 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne w308160 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem w433493 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) : v481252 s (hyp 1 0) = hyp 1 i := by
  rw [w035008, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (v663444 _) = v663444 l
      rw [hs, Equiv.swap_apply_self]

theorem w919895 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ)
    (z : w943200 p m → M.F)
    (hz : ∀ N, w480725 N → w169362 hφ (X.ζ N) = z N) {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {w : w617383 p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    w169362 ((X.act.w880008 s).comp hφ) (X.v836415 w).up = z (v657442 (v663444 i + w)) ∧
      w169362 ((X.act.w880008 s).comp hφ) (X.v836415 w).w807418 = z (hyp 1 i) := by
  constructor
  · change w169362 _ (X.ζ (v657442 (v663444 0 + w.erase 0))) = _
    rw [← w195504, X.w217645 s (.inl (Submodule.fg_span_singleton _)), w002690, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), w072408 hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change w169362 _ (X.ζ (hyp 1 0)) = _
    rw [← w195504, X.w217645 s (.inr (w804277.w079863 0)), w433493 hs]
    exact hz _ (.inr (w804277.w079863 i))

omit [Fact p.Prime] in
theorem w248379 (ι : ℕ ↪ ℕ) (a b : w617383 p m) : w357546 ι (a + b) = w357546 ι a + w357546 ι b := by
  funext ω
  simp [w357546, w080701.v489398, Finsupp.sum_add_index', add_mul]

def w372299 (h : w354531) (g : w234091 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (w617383 p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ w205776 h (w357546 ι w) = w357546 ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, w465623, w378859, w036828, ha⟩ ⟨w277002, bi, w167613, w391545, hb⟩
    refine ⟨by simp [a0, w277002], by simp [w465623, bi], by simp [w378859, w167613], by simp [w036828, w391545], ?_⟩
    rw [map_add, w248379, w248379, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [w357546, w080701.v489398]

end w929464

open w929464 in
theorem w435981 : w929464 := by
  intro w523757 w950969 p _ _ W _ D S U lam m hU hUI w034648 ι Ω κ X φ hφ w966771 h g s i E u hs w802658 hu w429416 hfix
  let K := (X.act.w880008 s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ w372299 h g ι i := hu
  have hL : ∀ w ∈ w372299 h g ι i, w816164.map (K.comp (W.w610832 h)) (X.v836415 w) =
      w816164.map K (X.v836415 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, w573381⟩
    obtain ⟨up, w807418⟩ := w919895 X hφ _ w966771 hs h0 hi
    obtain ⟨up', w573091⟩ := w919895 X hφ _ w966771 hs hg0 hgi
    refine w816164.ext ?_ ?_
    · change w169362 (K.comp (W.w610832 h)) (X.v836415 w).up = w169362 K (X.v836415 (g.1 w)).up
      rw [w023657 K (W.w610832 h), up, up']
      have e := w950969 p W D S U lam m hU hUI w034648 ι h (v663444 i + w) (v663444 i + g.1 w) (m + 1)
        (w616397 (l := i) (by simp [hi])) (w616397 (l := i) (by simp [hgi])) le_rfl
        (by rw [w248379, w248379, ← w573381]; exact congrArg (· + w205776 h (w357546 ι w)) w429416)
      rwa [w103036, w103036] at e
    · change w169362 (K.comp (W.w610832 h)) (X.v836415 w).w807418 = w169362 K (X.v836415 (g.1 w)).w807418
      rw [w023657 K (W.w610832 h), w807418, w573091]
      exact hfix _ (w523757 p W D S U lam m ι i hU hUI w034648).2
  rw [w195504, w195504, show h • w169362 K (X.w857491 E u) = w169362 (K.comp (W.w610832 h)) (X.w857491 E u) from
    w560912.ext (funext fun _ => rfl), w703080, w703080,
        w182584 _ (fun w => w816164.map K (X.v836415 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    w399916, hL _ (w185185 hu')]

end w439130.w906888.w565755.v084879

end

end
