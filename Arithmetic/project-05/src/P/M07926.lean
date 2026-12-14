module

public import P.M98568
import P.M19421
import P.M17866
import P.M59466

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w080701

section Digits
variable (p : ℕ)
def v040221 (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def w117678 (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def w467582 (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem w409470 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    v040221 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [v040221, ZMod.natCast_val, ZMod.castHom_apply]
private theorem v585129 : 0 < p := (Fact.out : p.Prime).pos
private theorem w084293 {j n : ℕ} (h : j ≤ n) (v : ℕ) : v040221 p j (v : ZMod (p ^ n)) = v := by
  rw [w409470 h, map_natCast]
private theorem w268264 (j : ℕ) {q : ℕ} (x : ZMod q) : (v040221 p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem w066523 (i : ℕ) {q : ℕ} (x : ZMod q) : (w117678 p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem w689658 (j : ℕ) (x : ZMod (p ^ (j + 1))) : (w467582 p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem w903274 {i n : ℕ} (h : i < n) (v : ℕ) : w117678 p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [w117678, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem w159948 (j v : ℕ) : w467582 p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [w467582, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def w829236 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem w580187 {n : ℕ} (x : ZMod (p ^ (n + 1))) : w117678 p 0 x = w829236 p n x := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.natCast_val, w829236, ZMod.castHom_apply]
private theorem w322240 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : v527728 f) : v527728 fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem w864772 (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (w117678 p 0 x, w467582 p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [w066523, w689658, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem w315292 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : v040221 p j (x + y) = v040221 p j x + v040221 p j y := by
  rw [w409470 h, w409470 h, w409470 h, map_add]
theorem w574632 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : v040221 p j (x * y) = v040221 p j x * v040221 p j y := by
  rw [w409470 h, w409470 h, w409470 h, map_mul]
theorem w659106 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    v040221 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := w409470 h x
theorem w517652 {n : ℕ} (x : ZMod (p ^ n)) : v040221 p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem w619936 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : v040221 p i (v040221 p j x) = v040221 p i x :=
  w084293 h _
theorem w511416 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p j x = v040221 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [w409470 h, w409470 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← w409470 h, v040221, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem w385424 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (v040221 p j x) := by
  rw [w409470 h]
  exact hx.map _
theorem w791363 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ w117678 p 0 x ≠ 0 := by
  rw [w117678, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem w480008 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : w117678 p i (v040221 p j x) = w117678 p i x :=
  w903274 h _
theorem w935323 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : w117678 p i (w467582 p j x) = w117678 p (i + 1) x := by
  rw [w117678, w689658, Nat.div_div_eq_div_mul, ← pow_succ', w117678]
theorem w142077 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : w117678 p 0 (x + y) = w117678 p 0 x + w117678 p 0 y := by
  simp only [w580187, map_add]
theorem w197875 {n : ℕ} (x y : ZMod (p ^ (n + 1))) : w117678 p 0 (x * y) = w117678 p 0 x * w117678 p 0 y := by
  simp only [w580187, map_mul]
theorem w884073 {j n : ℕ} (h : j ≤ n) : v527728 (v040221 p j : ZMod (p ^ n) → _) := by
  rw [funext (w409470 h)]
  exact w904530 (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem w349071 (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => w117678 p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => w864772 n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [w935323, Fin.val_succ] using congrFun h i.succ
private theorem w820890 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => w117678 p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨w349071 n, by simp⟩
private theorem w346730 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (w117678 p 0 x, w467582 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨w864772 j, by simp [pow_succ']⟩
theorem w898873 {i n : ℕ} (h : i < n) : v527728 (w117678 p i : ZMod (p ^ n) → _) :=
  (w322240 (w820890 n)
    (w904530 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem w628907 (j : ℕ) : v527728 (w467582 p j) :=
  (w322240 (w346730 j)
    (w904530 (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem w510632 (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => w117678 p i x :=
  w820890 n
theorem w660867 (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (w117678 p 0 x, w467582 p j x) :=
  w346730 j
theorem w055889 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    w467582 p j (x + y) = w467582 p j x + w467582 p j y + κ (w117678 p 0 x) (w117678 p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, w159948, split, Nat.mul_add_div v585129]
  simp [w467582, w066523]
theorem w632204 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    w467582 p j (β * x) = v040221 p j β * w467582 p j x + κ (w117678 p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, w159948, split, Nat.mul_add_div v585129, Nat.cast_add, Nat.cast_mul]
  simp only [v040221, w467582, w066523, pow_zero, Nat.div_one]
theorem w202074 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    w467582 p j (x + up p j y) = w467582 p j x + y ∧ w117678 p 0 (x + up p j y) = w117678 p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, w159948, Nat.add_mul_div_left _ _ v585129, Nat.cast_add, ZMod.natCast_zmod_val, w467582]
  · rw [cast, w903274 j.succ_pos]
    simp [w117678]
theorem w364590 (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (v040221 p j x) = p * x := by
  rw [up, w268264, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem w693125 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      w117678 p i (∑ α, a α * x α) = ∑ α, w117678 p 0 (a α) * w117678 p i (x α) + κ fun α => v040221 p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, w903274 hi, split, Nat.mul_add_div (pow_pos v585129 i), Nat.cast_add, Nat.cast_sum]
  simp only [w268264, w117678, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section w738162
def w666990 (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def w666990.w231743 {R : Type} [CommRing R] (g : w666990 R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem w666990.w902114 {R : Type} [CommRing R] (g : w666990 R) : ∀ᶠ n in atTop, w666990.w231743 g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n w278090 w641148
  refine ⟨fun l hl => hN l (w278090.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with w305471 | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 w305471, hk⟩)).trans_lt w641148
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def v489398 (a : ℕ →₀ ZMod q) : w131897 → ZMod q := fun ω => a.sum fun l c => c * v724479 q (ι l) ω
def w490805 (n : ℕ) : Finset v642603 := (Finset.range n).image fun l => v558972 q (ι l)
private theorem w920854 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {n : ℕ} (h : w666990.w231743 g n) :
    Renaming (w975521.v089970 ι hq g.1) (w490805 q ι n) :=
  w975521.w331766 ι hq (w975521.w819199 ι hq g.1) (fun ω _ => w975521.w576310 ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem w482423 : ∃ ρ : w666990 (ZMod q) →* w328301, 2 ≤ q → ∀ g, (∀ a, w205776 (ρ g) (v489398 q ι a) = v489398 q ι (g.1 a)) ∧
    ∀ n, w666990.w231743 g n → Renaming (ρ g).1 (w490805 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((w975521.v089970 ι hq).comp (w666990 (ZMod q)).subtype).codRestrict (w354531 v642603) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => w975521.w819199 ι hq g.1 ω a, fun n => w920854 q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (w666990.w902114 g).exists
    exact ⟨_, w920854 q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def w687699 : w666990 (ZMod q) →* w328301 := (w482423 q ι).choose
variable {q}
theorem w257700 (hq : 2 ≤ q) (g : w666990 (ZMod q)) (a) : w205776 (w687699 q ι g) (v489398 q ι a) = v489398 q ι (g.1 a) :=
  ((w482423 q ι).choose_spec hq g).1 a
theorem w480470 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {n} (h : w666990.w231743 g n) : Renaming (w687699 q ι g).1 (w490805 q ι n) :=
  ((w482423 q ι).choose_spec hq g).2 n h
theorem w037283 (l : ℕ) : v489398 q ι (Finsupp.single l 1) = v724479 q (ι l) :=
  funext fun ω => w975521.w567384 ι ω l
theorem w964112 (a b) : v489398 q ι (a + b) = fun ω => v489398 q ι a ω + v489398 q ι b ω :=
  funext fun ω => (w975521.ev q ι ω).map_add a b
theorem w246463 (c : ZMod q) (a) : v489398 q ι (c • a) = fun ω => c * v489398 q ι a ω :=
  funext fun ω => (w975521.ev q ι ω).map_smul c a
theorem w968086 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (v489398 q ι a) (w490805 q ι n : Set v642603) :=
  fun _ _ agree => w975521.w480998 ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem w216583 (hq : 2 ≤ q) (n : ℕ) : (w036615.v114596 (w490805 q ι n)).Is fun ω (l : Fin n) => v724479 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (w975521.w851228 hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (w975521.w851228 hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem w374223 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (w687699 q ι g).1 (s.image (fun l => v558972 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => v558972 q (ι l)) := by
  obtain ⟨n, hn⟩ := (w666990.w902114 g).exists
  rw [← Finset.image_union]
  refine w975521.w331766 ι hq (fun ω a => congrFun (w257700 ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((w480470 ι hq hn).v308409.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def w135277 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (w117678 p 0) (by simp [w117678])
private theorem w912278 (a : ℕ →₀ ZMod (p ^ (n + 1))) : w135277 a = w975521.w199037 (w829236 p n) a :=
  Finsupp.ext fun l => w580187 (a l)
private theorem w400282 {x : ZMod (p ^ (n + 1))} (h : w117678 p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def w717044 (p n : ℕ) [Fact p.Prime] : w975521.w739545 (w829236 p n) where
  sec c := c.val
  w494454 := by simp
  w009431 := by rw [ZMod.val_one, Nat.cast_one]
  w807209 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := w400282 ((w580187 x).trans h)
theorem w045009 : ∃ b : w666990 (ZMod (p ^ (n + 1))) →* w666990 (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (w135277 a) = w135277 (g.1 a)) ∧ ∀ h m, w666990.w231743 h m → ∃ g, b g = h ∧ w666990.w231743 g m := by
  let b : w666990 (ZMod (p ^ (n + 1))) →* w666990 (ZMod p) :=
    { toFun g := ⟨w975521.w317159 (w829236 p n) g.1, g.2.mono fun l hl => by
        rw [w975521.w064293, w975521.w356734, LinearEquiv.coe_coe, hl, w975521.w407788, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (w975521.w514334 _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (w975521.w823815 _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, w666990.w231743 h m → w666990.w231743 g m := fun h => by
    obtain ⟨g, hg, col⟩ := (w717044 p n).w867373 h.1 _ fun l => (w717044 p n).w708723 (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, w975521.w739545.v139913]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((w717044 p n).w362377 _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [w912278, w912278]
  exact w975521.w169074 _ g.1.toLinearMap a
private theorem w860959 {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => w135277 (a i)) (i : σ ↪ ℕ) :
    ∃ g : w666990 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, w278090, w305471⟩ := w975521.w013038 _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (w717044 p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (w717044 p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have w573381 : ∀ l, w975521.w199037 (w829236 p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [w305471, w912278, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, w975521.w739545.w708723]
  obtain ⟨g, -, col⟩ := (w717044 p n).w867373 g₀ v w573381
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [w278090, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, w975521.w739545.v139913]
private theorem w536483 [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : w666990 (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    w369767 fun ω α => v489398 q ι (a α) ω := by
  convert (w750216 hq (i.trans ι)).w205776 (w687699 q ι g) using 1
  funext ω α
  rw [← h, ← w257700 ι hq, w037283]
  rfl
theorem w911203 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => w135277 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : w666990 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  w860959 a h i
theorem w606606 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => w135277 (a i)) : w369767 fun ω α => v489398 _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := w860959 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact w536483 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem w063844 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : w369767 fun ω α => v489398 p ι (a α) ω := by
  obtain ⟨g, w278090, hg⟩ := w975521.w013038 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact w536483 ι (Fact.out : p.Prime).two_le (g := ⟨g, w278090⟩) hg
private theorem w358576 {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem w922614 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, w117678 p 0 (g l l') = 0) : P g := by
  have w595399 : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ w117678 p 0 x = 0 := fun x => by rw [w791363, not_not]
  have : IsLocalHom (w829236 p n) := ⟨fun x hx => (w791363 x).2 ((w580187 x).trans_ne hx.ne_zero)⟩
  have := (w829236 p n).domain_isLocalRing
  refine w975521.w492574.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (w595399 _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := w400282 ((w595399 c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using w358576 hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := w358576 (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end w738162

def w339665 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def w734374 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem w418397 {p q : ℕ} [NeZero q] {E₁ E₂ : w131897 → ZMod q} (h : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w369767 (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) ∧ w704569 (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) (v908891 E₁ E₂) ∧
      w704569 (v908891 E₁ E₂) (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s) = e ∘ v908891 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (w546029 e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end w357961.w080701
