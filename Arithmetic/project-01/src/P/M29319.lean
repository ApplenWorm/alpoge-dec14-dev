import P.M33801

set_option autoImplicit false
noncomputable section
namespace w957154.W
open MvPolynomial IntermediateField w955610 Filter

def v510590 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure w558391 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : w911996 ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.w662836 y ∧ y ≠ 0 ∧ v159054 ℂ (v343061 y) + 1 = S.n ∧ v510590 (v343061 y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.v987712 y
structure w689164 where
  Ω : Type
  [w397363 : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  w641148 : Nonempty (w558391 s d ⊤)
attribute [instance] w689164.w397363 w689164.alg w689164.acl
abbrev w689164.F (W : w689164) := IntermediateField ℂ W.Ω
abbrev w689164.V (W : w689164) := ValuationSubring W.Ω
abbrev w384056 := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : w689164} (h : w384056) (O : W.V) (K T : W.F)
def w949109 : Prop := v510590 (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def w627172 : ℕ := (Algebra.trdeg ℂ K).toNat
def w137743 {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ w082618 O (fun i => y i / y j) D
def w806956 (j : ℕ) : Prop := ∀ (m : w558391 W.s W.d K) D, w137743 O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def v527894 : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def w465957 {K : W.F} (m : w558391 W.s W.d K) : Prop := ∀ D, w137743 O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ w001567 ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.v987712^[l] x) ≤ ε * m.S.d ^ l
def v721114 : Prop := v527894 O ∧ ∀ (K : W.F) (m : w558391 W.s W.d K), w465957 h O m
def v795985 : Prop := ∃ j j', w806956 O K j ∧ w806956 O T j' ∧ j' + w627172 K = j + w627172 T
def v192946 : Prop := w949109 K ∧ w949109 T ∧ K < T ∧ ∀ K', w949109 K' → K < K' → ¬ K' < T
def w377504 : Prop := ∀ K, w949109 K → K < T → ¬ v795985 O K T
def w929668 {T : W.F} (m : w558391 W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ v343061 m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ w137743 V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ w972657 V (adjoin ℂ (v343061 m.y)) (adjoin ℂ (v343061 (σ ∘ m.y)))
def w069822 : Prop := ∀ m : w558391 W.s W.d T, w929668 K m
def w397177 (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def w141995 : Prop := w949109 K ∧ w949109 T ∧ ∃ u ∉ K, T = v510590 (insert u K) ∧ ∃ b, (∃ F, w397177 F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev w954675 := ∀ W : w689164, W.F → Prop
variable (H : w954675) (h : w384056)
def w733555 {W : w689164} (K T : W.F) : Prop := w949109 K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def v824674 : Prop := ∀ (W : w689164) (K F : W.F) (b : ℕ), w949109 K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, w558391 W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : w558391 W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (v343061 m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, w137743 V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def w836032 : Prop := ∀ (W : w689164) (K T : W.F), w949109 K → w949109 T → (K < T → w627172 K < w627172 T) ∧ ∀ O, v527894 O → (∃! j, w806956 O K j) ∧
  (K ≤ T → ∀ j j', w806956 O K j → w806956 O T j' → j ≤ j' ∧ j' + w627172 K ≤ j + w627172 T)
def w849184 : Prop := ∀ (W : w689164) (K T : W.F) (m : w558391 W.s W.d T), w949109 K → K ≤ T → w929668 K m → w069822 K T
def w859593 : Prop := ∀ W : w689164, {K : W.F | w949109 K}.Countable
def w906487 : Prop := ∀ (W : w689164) (T : W.F), w949109 T → ∃ K, w733555 H K T
def w295655 : Prop := ∀ (W : w689164) (K T : W.F), H W K → w141995 K T → H W T
def v019152 : Prop := ∀ W : w689164, H W ⊥ ∧ ∀ K, H W K → w949109 K
def w993993 : Prop := ∀ (W : w689164) (K T : W.F), v192946 K T → ¬ w069822 K T → (∀ K' ≤ T, H W K' → K' ≤ K) → w141995 K T
def w630701 : Prop := ∀ (W : w689164) (K T : W.F), w141995 K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = v510590 (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * w874281 V ((W.s ^ b) ∘ a') * w874281 V a ^ W.d ^ b = (V.valuation u * w874281 V a') ^ W.d ^ b * w874281 V ((W.s ^ b) ∘ a)
def v441779 : Prop := ∀ (W : w689164) (O : W.V) (T : W.F), v721114 h O → w949109 T → w806956 O T 0 → w627172 T = 0
def w710748 : Prop := ∀ (W : w689164) (O : W.V) (K₀ K T : W.F), v721114 h O → v192946 K T → w733555 H K₀ K → v795985 O K₀ K → w377504 O T → ¬ w069822 K T
def w181230 (n : ℕ) : Prop := ∀ (W : w689164) (O : W.V) (K₀ T : W.F), v721114 h O → w949109 T → w627172 T = n → w733555 H K₀ T → v795985 O K₀ T
def w879315 : Prop := ∀ (W : w689164) (O : W.V) (K' K T : W.F), v721114 h O → w141995 K' K → w141995 K T → v795985 O K' K → ¬ w377504 O T
def w455145 : Prop := w710748 H h → ∀ (W : w689164) (O : W.V) (K' K T : W.F), (∀ n < w627172 T, w181230 H h n) → v721114 h O → v192946 K' K → w069822 K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → w141995 K T → v795985 O K' K → ¬ w377504 O T

section join
variable {H h} (w502884 : w836032) {W : w689164} {O : W.V} (o : v527894 O)
include w502884
theorem w972329 {K T : W.F} (k : w949109 K) (t : w949109 T) (l : K < T) : ∃ K', K ≤ K' ∧ v192946 K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (w627172 '' {K' | w949109 K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (w627172 T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (w502884 W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((w502884 W K' x a p).1 q)⟩
include o
theorem v795985.trans {A B C : W.F} (b : w949109 B) : v795985 O A B → v795985 O B C → v795985 O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((w502884 W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem v795985.up {A B C : W.F} (a : w949109 A) (b : w949109 B) (c : w949109 C) (w085426 : A ≤ B) (w910061 : B ≤ C) : v795985 O A C → v795985 O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((w502884 W B B b b).2 O o).1.exists
  have := ((w502884 W A B a b).2 O o).2 w085426 i j p q
  have := ((w502884 W B C b c).2 O o).2 w910061 j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem v044035 (w502884 : w836032) (w426023 : w906487 H) (w731930 : w295655 H) (g : w993993 H) (st : w710748 H h) (w955566 : w879315 h) (w709898 : w455145 H h) (n : ℕ) : w181230 H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T w942729 t rfl ⟨w450000, le, h0, w382937⟩
  by_cases u : w377504 O T
  swap
  · simp only [w377504, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := w426023 W K k
    exact ((ih _ ((w502884 W K T k t).1 l) W O K₁ K w942729 k rfl q).trans w502884 w942729.1 k s).up w502884 w942729.1 q.1 w450000 t
      (w382937 _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((w502884 W K₀ K₀ t t).2 O w942729.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := w972329 w502884 w450000 t lt
  have q : w733555 H K₀ K := ⟨w450000, l, h0, fun x a b => w382937 x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((w502884 W K T m.1 t).1 m.2.2.1) W O K₀ K w942729 m.1 rfl q
  have w656176 := g W K T m (st W O K₀ K T w942729 m q s u) fun x a b => (w382937 x a b).trans l
  rcases l.eq_or_lt with rfl | w815567
  · exact absurd (w382937 T le_rfl (w731930 W _ T h0 w656176)) lt.not_ge
  obtain ⟨K', l', m'⟩ := w972329 w502884 w450000 m.1 w815567
  have s' := s.up w502884 w942729.1 w450000 m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : w069822 K' K
  · exact absurd u (w709898 st W O K' K T ih w942729 m' r hh w656176 s')
  · exact absurd u (w955566 W O K' K T w942729 (g W K' K m' r hh) w656176 s')

end w957154.W
