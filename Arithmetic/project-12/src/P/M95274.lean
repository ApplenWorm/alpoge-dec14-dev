import P.M86628
import P.M74198

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [w972389 K t]
local notation "ι" => algebraMap K F

def v594492 : w321541 K t := ⟨t, w746692⟩
variable {K t} in
def w915899 (g : w321541 K t) : Prop := ∃ c : K, (g : F) = ι c

structure v035323 where
  V : Type
  root : V
  κ : V → Type
  w397363 : ∀ x, Field (κ x)
  G : ∀ x, w265480 (κ x)
  ρ : ∀ x, w321541 K t →+* κ x
  ker : ∀ g : w321541 K t, v885041 K t g < 1 ↔ ∀ x, ρ x g = 0
  w193935 : ∀ g : w321541 K t, w915899 g → ∀ x, ρ x g = 0 → v885041 K t g < 1
  w758479 : ∀ x z, z ∈ (G x).C ↔ ∃ g, w915899 g ∧ z = ρ x g
  w225942 : ∀ x, ρ x (v594492 K t) ∉ (G x).C
  Adj : w321541 K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (v594492 K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] v035323.w397363

variable {K t}
theorem w915899.add {f g : w321541 K t} (a : w915899 f) (b : w915899 g) : w915899 (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem w915899.v121055 {f g : w321541 K t} (a : w915899 f) (b : w915899 g) : w915899 (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem w915899.mul {f g : w321541 K t} (a : w915899 f) (b : w915899 g) : w915899 (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem w915899.pow {f : w321541 K t} (a : w915899 f) (n : ℕ) : w915899 (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem w915899.v122109 : w915899 (1 : w321541 K t) := ⟨1, by simp⟩

namespace v035323
variable (R : v035323 K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (v594492 K t)
def w767388 (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, w915899 g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem v337716 {g : w321541 K t} (a : w915899 g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.w758479 x _).2 ⟨g, a, rfl⟩
theorem w946033 {g : w321541 K t} (a : w915899 g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.w193935 g a x h) x'
theorem w767388.v990159 {g : w321541 K t} (a : w915899 g) : R.w767388 0 fun x => R.ρ x g :=
  ⟨fun x => w265480.H.v337716 (v337716 a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem w767388.congr (a : R.w767388 k y) (h : ∀ x, z x = y x) : R.w767388 k z := by rwa [funext h]
theorem w767388.add (a : R.w767388 k y) (b : R.w767388 k z) : R.w767388 k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem w767388.mul (a : R.w767388 j y) (b : R.w767388 k z) : R.w767388 (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (v337716 hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (v337716 hg' f.1))
  have w915672 := mul_lt_one_of_lt_of_le (a f hf) c2
  have w905775 := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at w915672 w905775
  convert Valuation.map_add_lt _ w915672 w905775 using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem w767388.pow (a : R.w767388 j y) (n : ℕ) : R.w767388 (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (w767388.v990159 w915899.v122109).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem w767388.up (o : R.w767388 1 fun _ => 1) (a : R.w767388 j y) (h : j ≤ k) : R.w767388 k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem w767388.add' (o : R.w767388 1 fun _ => 1) (a : R.w767388 j y) (b : R.w767388 k z) :
    R.w767388 (max j k) fun x => y x + z x := (w767388.up o a (le_max_left _ _)).add (w767388.up o b (le_max_right _ _))
theorem v130047 {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (w265480.v791575 hc h0 d)
theorem v254319 {κ : Type} [Field κ] (G : w265480 κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.v113332 h)
theorem v569708 {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.w767388 k y ∧ R.w767388 k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, w915899 g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.w758479 _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine v130047 (sub_mem (mul_mem b (v337716 hg _)) (v337716 hg' _)) (d := f.2) ?_
      have w915672 := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at w915672
      convert Valuation.map_sub_lt _ (a2 f hf) w915672 using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [w946033 hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have w456038 := key ⟨x, d⟩ (by simp)
    have w475049 := key ⟨x', d'⟩ (by simp)
    simp only at w456038 w475049
    have w303567 := w946033 (((ha.pow (2 ^ n)).mul hg).v121055 hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, w456038]) x'
    rw [map_sub, map_mul, map_pow] at w303567
    exact v254319 (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination w475049 - w303567))
variable (o : R.w767388 1 fun _ => 1) (w163234 : R.w767388 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o w163234 hc
theorem w245381 (m n : ℕ) (a : R.w767388 j fun x => c x ^ 2 ^ m) (b : R.w767388 k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, w915899 g ∧ ∀ x, c x = R.ρ x g := v569708 hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using w163234.pow k, b, by simp [max_eq_right h]⟩
theorem w064746 (m n : ℕ) (hy : R.w767388 j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.w767388 j fun x => c x ^ 2 ^ m * y x) (b : R.w767388 k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, w915899 g ∧ ∀ x, c x = R.ρ x g := v569708 hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add w163234).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end v035323

macro "w113447" o:term : tactic => `(tactic| ((apply v035323.w767388.up $o); (focus (repeat' with_reducible first | assumption | exact v035323.w767388.v990159 (by assumption) | apply v035323.w767388.add' $o | apply v035323.w767388.mul | apply v035323.w767388.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : w321541 K t) : (Φ.S x).w579066 g ≤ 1 := w931542.1 g.2 _ (Φ.w290733 x)
omit [w972389 K t] in
theorem Frame.w278090 (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).w579066 (t - ι c) := by
  have := (Φ.w290733 x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.v379739 (x : Φ.V) : (Φ.S x).w579066 t = 1 := le_antisymm (Φ.le x (v594492 K t)) (by simpa using Φ.w278090 x 0)
theorem Frame.v881710 (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).w579066 m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.v379739 x
def Frame.v040221 (o : Φ.w767388 1 fun _ => 1) : v035323 K t where
  V := Φ.V
  root := Φ.root
  κ x := w533961 (Φ.S x)
  w397363 _ := inferInstance
  G x := tow265480 (Φ.w928708 x)
  ρ x := { toFun g := w398963 (Φ.S x) g
           map_one' := w499298
           map_mul' a b := w485818 (Φ.le x a) (Φ.le x b)
           map_zero' := w735626 (by simp)
           map_add' a b := w571952 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => w735626 (w575303.1 h _ (Φ.w290733 x)), fun h => w575303.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.w069986 w hw
    exact hx.lt_one_iff_lt_one.1 ((w360410 (Φ.le x g)).1 (h x))⟩
  w193935 := by
    rintro g ⟨c, hc⟩ x h
    have := (w360410 (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [w458825]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.w290733 x).1 1 c).2 (by simpa using b))
  w758479 x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (w458825 c).le.trans (by simpa using ((Φ.w290733 x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  w225942 x := fun ⟨c, h, e⟩ => (Φ.w278090 x c).not_gt ((w625997 (Φ.v379739 x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show w340883 f.2 (w398963 _ m) = max 1 (w340883 f.2 (w398963 _ t))
    refine (w572552 (S := Φ.S f.1) f.2 (Φ.v881710 f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (w572552 (S := Φ.S f.1) f.2 (Φ.v379739 f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨v594492 K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.w767388.le {k : ℕ} {Y : Φ.V → F} (a : Φ.w767388 k Y) (x : Φ.V) : (Φ.S x).w579066 (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using w997937 (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.v379739] using w997937 (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.w278090 x c).not_gt hc).elim
theorem Frame.w767388.v040221 (o : Φ.w767388 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.w767388 k Y) :
    (Φ.v040221 o).w767388 k fun x => w398963 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((w647833 (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (w572552 (S := Φ.S x) d (Φ.v379739 x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).w579066 (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.v881710 x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).w579066 (ι c) ≤ 1 := by
      have b := (w997937 (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).w579066 (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : w321541 K t := ⟨ι c, (w458825 c).le.trans (by simpa using ((Φ.w290733 e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.v881710 f.1 h.2.1
    have m1 : (Φ.v040221 o).ρ f.1 m ≠ 0 := fun z => ((w360410 (Φ.le f.1 m)).1 z).ne (Φ.v881710 f.1 h.2.1)
    have e0 : w398963 (Φ.S f.1) ((m : F) ^ k) = w398963 (Φ.S f.1) m ^ k := map_pow ((Φ.v040221 o).ρ f.1) m k
    have e1 : w398963 (Φ.S f.1) (Y f.1) / w398963 (Φ.S f.1) m ^ k - w398963 (Φ.S f.1) (ι c) =
        w398963 (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have w066881 : w398963 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).w579066 (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).w579066 ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [w332196 (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ w066881), ← e0, ← w485818 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (w340883 (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (w647833 (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end w439130.w208215
