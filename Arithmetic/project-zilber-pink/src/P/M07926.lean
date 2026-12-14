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

private def w829236 (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem w580187 {n : ℕ} (x : ZMod (p ^ (n + 1))) : w117678 p 0 x = w829236 p n x := by
  rw [w117678, w829236, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem w659106 {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    v040221 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [v040221, ZMod.natCast_val, ZMod.castHom_apply]

theorem w315292 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p j (x + y) = v040221 p j x + v040221 p j y := by simp only [w659106 h, map_add]

theorem w574632 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p j (x * y) = v040221 p j x * v040221 p j y := by simp only [w659106 h, map_mul]

theorem w517652 {n : ℕ} (x : ZMod (p ^ n)) : v040221 p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem w619936 {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    v040221 p i (v040221 p j x) = v040221 p i x := by
  simp only [w659106, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem w511416 {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    v040221 p j x = v040221 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [w659106 h, w659106 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem w385424 {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (v040221 p j x) := by rw [w659106 h]; exact hx.map _

theorem w791363 {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ w117678 p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, w117678, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem w480008 {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    w117678 p i (v040221 p j x) = w117678 p i x := by
  simp only [w117678, v040221, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem w935323 (i j : ℕ) (x : ZMod (p ^ (j + 1))) : w117678 p i (w467582 p j x) = w117678 p (i + 1) x := by
  rw [w117678, w117678, w467582, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem w142077 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    w117678 p 0 (x + y) = w117678 p 0 x + w117678 p 0 y := by simp [w117678]

theorem w197875 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    w117678 p 0 (x * y) = w117678 p 0 x * w117678 p 0 y := by simp [w117678]

private theorem w544846 {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : v527728 f) : v527728 (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem w884073 {j n : ℕ} (h : j ≤ n) : v527728 (v040221 p j : ZMod (p ^ n) → _) := by
  rw [show (v040221 p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (w659106 h)]
  exact w904530 _ (ZMod.ringHom_surjective _)

theorem w510632 (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => w117678 p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [w117678, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem w898873 {i n : ℕ} (h : i < n) : v527728 (w117678 p i : ZMod (p ^ n) → _) :=
  w544846 (Equiv.ofBijective _ (w510632 (p := p) n))
    (w904530 (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem w628907 (j : ℕ) : v527728 (w467582 p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (w117678 p 0 x, w467582 p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (w510632 (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← w935323] using congrArg (w117678 p i) h1
  exact w544846 (Equiv.ofBijective _ hb)
    (w904530 (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem w780866 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] w780866

private theorem w903274 {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    w117678 p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [w117678, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem w399723 (j r h : ℕ) :
    w467582 p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [w467582, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem w660867 (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (w117678 p 0 x, w467582 p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun w085426 ↦ ⟨((w085426.1.val + p * w085426.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [w399723, w903274 (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt w085426.1)]
  simp

theorem w055889 (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    w467582 p j (x + y) = w467582 p j x + w467582 p j y + κ (w117678 p 0 x) (w117678 p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, w399723]
  simp only [w117678, w467582, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem w632204 (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    w467582 p j (β * x) = v040221 p j β * w467582 p j x + κ (w117678 p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have w728137 : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [w728137, w399723]
  simp only [w117678, w467582, v040221, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem w202074 (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    w467582 p j (x + up p j y) = w467582 p j x + y ∧ w117678 p 0 (x + up p j y) = w117678 p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, w399723, w903274 (Nat.succ_pos j)]
  simp [w467582, w117678]

theorem w364590 (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (v040221 p j x) = p * x := by
  rw [up, v040221, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem w693125 {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      w117678 p i (∑ α, a α * x α) = ∑ α, w117678 p 0 (a α) * w117678 p i (x α) + κ fun α => v040221 p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, w903274 hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [v040221, w117678, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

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
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with w160814 | w160814
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 w160814))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l w160814] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def v489398 (a : ℕ →₀ ZMod q) : w131897 → ZMod q := fun ω => a.sum fun l c => c * v724479 q (ι l) ω

def w490805 (n : ℕ) : Finset v642603 := (Finset.range n).image fun l => v558972 q (ι l)

private theorem w429321 (a : ℕ →₀ ZMod q) (ω : w131897) : v489398 q ι a ω = w975521.ev q ι ω a := by
  simp [v489398, w975521.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem w324501 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {n : ℕ} (h : w666990.w231743 g n) :
    Renaming (w975521.v089970 ι hq g.1) (w490805 q ι n) :=
  w975521.w331766 ι hq (w975521.w819199 ι hq g.1)
    (fun ω _ hn => w975521.w576310 ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem w482423 : ∃ ρ : w666990 (ZMod q) →* w328301, 2 ≤ q → ∀ g,
    (∀ a, w205776 (ρ g) (v489398 q ι a) = v489398 q ι (g.1 a)) ∧
    ∀ n, w666990.w231743 g n → Renaming (ρ g).1 (w490805 q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨w975521.v089970 ι hq g.1, (w666990.w902114 g).exists.elim fun _ hn =>
      ⟨_, w324501 q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => w324501 q ι hq hn⟩⟩
    change v489398 q ι a ((w975521.v089970 ι hq g.1).symm ω) = _
    rw [w429321, w429321]
    exact w975521.w819199 ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def w687699 : w666990 (ZMod q) →* w328301 := (w482423 q ι).choose

variable {q}

theorem w257700 (hq : 2 ≤ q) (g : w666990 (ZMod q)) (a) :
    w205776 (w687699 q ι g) (v489398 q ι a) = v489398 q ι (g.1 a) :=
  (Classical.choose_spec (w482423 q ι) hq g).1 a

theorem w480470 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {n} (h : w666990.w231743 g n) :
    Renaming (w687699 q ι g).1 (w490805 q ι n) :=
  (Classical.choose_spec (w482423 q ι) hq g).2 n h

theorem w037283 (l : ℕ) : v489398 q ι (Finsupp.single l 1) = v724479 q (ι l) :=
  funext fun _ => by simp [v489398]

theorem w964112 (a b) : v489398 q ι (a + b) = fun ω => v489398 q ι a ω + v489398 q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem w246463 (c : ZMod q) (a) : v489398 q ι (c • a) = fun ω => c * v489398 q ι a ω :=
  funext fun _ => by simp [v489398, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem w968086 {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (v489398 q ι a) (w490805 q ι n : Set v642603) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [v724479, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem w216583 (hq : 2 ≤ q) (n : ℕ) :
    (w036615.v114596 (w490805 q ι n)).Is fun ω (l : Fin n) => v724479 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, w036615.v910903, v973332.move, Setoid.comap_rel, w357961.w253013, Setoid.ker_def]
  simp only [w036615.v114596, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (w975521.w851228 hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (w975521.w851228 hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem w374223 (hq : 2 ≤ q) {g : w666990 (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (w687699 q ι g).1 (s.image (fun l => v558972 q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => v558972 q (ι l)) := by
  have w000881 : ∀ ω a, w975521.ev q ι ((w687699 q ι g).val.symm ω) a =
      w975521.ev q ι ω (g.val a) := fun ω a => by
    simpa [w975521.ev, v489398, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (w257700 ι hq g a) ω
  have w220781 : ∀ ω (n : v642603), (∀ l, v558972 q (ι l) ≠ n) → (w687699 q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (w666990.w902114 g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((w480470 ι hq hN).1 ((w687699 q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine w975521.w331766 ι hq w000881 w220781
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def w135277 (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (w117678 p 0) (by simp [w117678])

private theorem w400282 {x : ZMod (p ^ (n + 1))} (h : w117678 p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [w117678, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def w717044 (p n : ℕ) [Fact p.Prime] : w975521.w739545 (w829236 p n) where
  sec c := c.val
  w494454 := by simp
  w009431 := by rw [ZMod.val_one, Nat.cast_one]
  w807209 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := w400282 ((w580187 x).trans h)

private theorem w153237 (a : ℕ →₀ ZMod (p ^ (n + 1))) : w135277 a = w975521.w199037 (w829236 p n) a :=
  Finsupp.ext fun k => by
    simp only [w135277, w975521.w199037, Finsupp.mapRange_apply]; exact w580187 _

theorem w045009 : ∃ b : w666990 (ZMod (p ^ (n + 1))) →* w666990 (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (w135277 a) = w135277 (g.1 a)) ∧ ∀ h m, w666990.w231743 h m → ∃ g, b g = h ∧ w666990.w231743 g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      w975521.w317159 (w829236 p n) g (w975521.w199037 (w829236 p n) a) =
        w975521.w199037 (w829236 p n) (g a) := w975521.w169074 _ _ a
  have w855606 {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (w975521.w199037 (w829236 p n) a) = e' (w975521.w199037 (w829236 p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (w717044 p n).w708723 z]; exact h _
  let b : w666990 (ZMod (p ^ (n + 1))) →* w666990 (ZMod p) :=
    { toFun := fun g => ⟨w975521.w317159 (w829236 p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, w975521.w407788, map_one] at this⟩
      map_one' := Subtype.ext (w855606 fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (w855606 fun a => by
        show w975521.w317159 _ (g.1 * g'.1) _ = w975521.w317159 _ g.1 (w975521.w317159 _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, w666990.w231743 h m → ∃ g, b g = h ∧ w666990.w231743 g m := by
    intro h m hm
    obtain ⟨g, hg, w573381⟩ := (w717044 p n).w867373 h.1 (fun k => if k < m then
      (w717044 p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (w717044 p n).w708723 _
        · rw [w975521.w407788, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [w573381, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [w573381]; simp only [hl, ↓reduceIte]; exact ((w717044 p n).w362377 _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [w153237, w153237]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (w666990.w902114 h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem w911203 {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => w135277 (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : w666990 (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', w000881, hh⟩ := w975521.w013038 (fun l => w135277 (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (w717044 p n).lift (h' (Finsupp.single k 1))
  have w573381 : ∀ k, w975521.w199037 (w829236 p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← w153237, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, w975521.w739545.w708723]
  obtain ⟨g, -, hg⟩ := w975521.w739545.w867373 (w717044 p n) h' v w573381
  have w965006 : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (w000881.and w965006).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, w975521.w739545.v139913]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem w582957 (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : w666990 (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    w369767 fun ω α => v489398 q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert w369767.w205776 (w750216 (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (w687699 q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← w257700 ι hq, w037283]
  simp

theorem w606606 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => w135277 (a i)) : w369767 fun ω α => v489398 _ ι (a α) ω :=
  w582957 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (w911203 _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem w063844 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : w369767 fun ω α => v489398 p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine w582957 ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, w000881, hh⟩ := w975521.w013038 (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, w000881⟩, hh⟩

theorem w922614 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, w117678 p 0 (g l l') = 0) : P g := by
  have w247376 (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ w117678 p 0 x = 0 := by rw [w791363, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, w247376] at ha hb ⊢
    rw [w142077, ha, hb, add_zero]
  refine w975521.w492574.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (w247376 _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases w721173 : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := w400282 ((w247376 c).1 (hc.2 w721173.1 w721173.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end w738162

def w339665 {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def w734374 {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def w250227 {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem w418397 {p q : ℕ} [NeZero q] {E₁ E₂ : w131897 → ZMod q} (h : w369767 (v908891 E₁ E₂))
    (s : OnePoint (ZMod p)) :
    w369767 (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) ∧
      w704569 (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) (v908891 E₁ E₂) ∧
      w704569 (v908891 E₁ E₂) (v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s)) := by
  rw [show v908891 (w339665 E₁ E₂ s) (w734374 E₁ E₂ s) = fun ω => w250227 s (v908891 E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨w063112.w523873 h _, fun _ _ => congrArg _,
    fun _ _ hω => (w250227 s).injective hω⟩

end w357961.w080701
