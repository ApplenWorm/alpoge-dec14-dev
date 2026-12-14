module
public import P.M81914
public import P.M88450

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w384540 (m : ℕ) (F : w722280 g) : Prop :=
  ∀ x x' : w162124 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem w384540.add {m : ℕ} {F G : w722280 g} (hF : w384540 m F)
    (hG : w384540 m G) : w384540 m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem w384540.mul {m n : ℕ} {F G : w722280 g} (hF : w384540 m F)
    (hG : w384540 n G) : w384540 (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem w302920 (m : ℕ) : w384540 m (0 : w722280 g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem w539512 (F : w034115 g) : w384540 0 (w874333 g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : w144373 g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem w534172 (M : ℕ) (c : w935068 g M) :
    w384540 1 (w456002 (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * w970752 0 M (w144437 fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      w970752 0 M (w144437 fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem w763650 {ι : Type} (s : Finset ι) (f : ι → w722280 g)
    (hf : ∀ i, w384540 1 (f i)) : w384540 s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539512 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev w070333 (g : ℕ) : Subfield (w660187 g) := (w415910 g).fieldRange

theorem w968956 (F : w034115 g) :
    w415910 g (algebraMap (w034115 g) (FractionRing (w034115 g)) F) = w837711 g F :=
  IsFractionRing.lift_algebraMap (g := (w837711 g).toRingHom) w116852 F

theorem w210356 (F : w034115 g) :
    algebraMap (w722280 g) (w660187 g) (w874333 g F) = w837711 g F := rfl

theorem w403447 (F : w034115 g) : w837711 g F ∈ w070333 g :=
  ⟨_, w968956 F⟩

theorem w961563 {F : w034115 g} (hF : F ≠ 0) : w837711 g F ≠ 0 := fun h =>
  hF (w116852 (h.trans (map_zero (w837711 g)).symm))

theorem w698646 {r : w660187 g} (hr : r ∈ w070333 g) :
    ∃ a b : w034115 g, b ≠ 0 ∧ r * w837711 g b = w837711 g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := w034115 g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, w968956, w968956,
    div_mul_cancel₀ (w837711 g a) (w961563 (nonZeroDivisors.ne_zero hb))]

def w470069 (x : w660187 g) : Prop :=
  ∃ F t : w722280 g, w317063 g t ≠ 0 ∧
    x * algebraMap (w722280 g) (w660187 g) t = algebraMap (w722280 g) (w660187 g) F

def w002207 (g : ℕ) : Subring (w660187 g) where
  carrier := {x | w470069 x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def w425899 (x : w660187 g) : w660187 g :=
  if h : w470069 x then
    w837711 g (w317063 g h.choose) / w837711 g (w317063 g h.choose_spec.choose)
  else 0

theorem w977579 {x : w660187 g} {F t F' t' : w722280 g} (ht : w317063 g t ≠ 0)
    (ht' : w317063 g t' ≠ 0)
    (h : x * algebraMap (w722280 g) (w660187 g) t = algebraMap (w722280 g) (w660187 g) F)
    (h' : x * algebraMap (w722280 g) (w660187 g) t' = algebraMap (w722280 g) (w660187 g) F') :
    w837711 g (w317063 g F) / w837711 g (w317063 g t) =
      w837711 g (w317063 g F') / w837711 g (w317063 g t') := by
  rw [div_eq_div_iff (w961563 (g := g) ht) (w961563 (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (w722280 g) (w660187 g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => w837711 g (w317063 g u)) key

theorem w586726 {x : w660187 g} {F t : w722280 g} (ht : w317063 g t ≠ 0)
    (h : x * algebraMap (w722280 g) (w660187 g) t = algebraMap (w722280 g) (w660187 g) F) :
    w425899 x = w837711 g (w317063 g F) / w837711 g (w317063 g t) := by
  have hx : w470069 x := ⟨F, t, ht, h⟩
  rw [w425899, dite_eq_left hx]
  exact w977579 hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem w789897 (F : w722280 g) : algebraMap (w722280 g) (w660187 g) F ∈ w002207 g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem w582256 (F : w722280 g) :
    w425899 (algebraMap (w722280 g) (w660187 g) F) = w837711 g (w317063 g F) := by
  rw [w586726 (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem w160719 {x x' : w660187 g} (hx : x ∈ w002207 g) (hx' : x' ∈ w002207 g) :
    w425899 (x + x') = w425899 x + w425899 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [w586726 ht h, w586726 ht' h', w586726 (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := w961563 ht
  have h2 := w961563 ht'
  simp only [map_add, map_mul]
  field_simp

theorem w371793 {x x' : w660187 g} (hx : x ∈ w002207 g) (hx' : x' ∈ w002207 g) :
    w425899 (x * x') = w425899 x * w425899 x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [w586726 ht h, w586726 ht' h', w586726 (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem w697065 {ι : Type} (s : Finset ι) (f : ι → w660187 g) (hf : ∀ i ∈ s, f i ∈ w002207 g) :
    w425899 (∑ i ∈ s, f i) = ∑ i ∈ s, w425899 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w582256 (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w160719 (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w694713 {r : w660187 g} (hr : r ∈ w070333 g) :
    r ∈ w002207 g ∧ w425899 r = r := by
  obtain ⟨a, b, hb, hab⟩ := w698646 hr
  have hb' : w317063 g (w874333 g b) ≠ 0 := by rwa [w423192]
  refine ⟨⟨w874333 g a, w874333 g b, hb', hab⟩, ?_⟩
  rw [w586726 (F := w874333 g a) hb' hab, w423192, w423192, ← hab,
    mul_div_cancel_right₀ r (w961563 hb)]

theorem w937747 (j : Fin g) {x : w660187 g} (hx : x ∈ w002207 g) :
    w895158 j x ∈ w002207 g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * w658798 j F - F * w658798 j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (w895158 j) h
  simp only [Derivation.leibniz, w831180, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (w722280 g) (w660187 g) t) * hd

theorem w752727 {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def w221145 (l : List (Fin g)) (x : w660187 g) : w660187 g :=
  l.foldr (fun j h => w895158 j h) x

theorem w547132 (l : List (Fin g)) (j : Fin g) (x : w660187 g) :
    w221145 (l ++ [j]) x = w221145 l (w895158 j x) := by
  simp [w221145, List.foldr_append]

theorem w462081 (l : List (Fin g)) (x x' : w660187 g) :
    w221145 l (x + x') = w221145 l x + w221145 l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (w895158 j) ih).trans (map_add _ _ _)

theorem w637018 (l : List (Fin g)) (F : w722280 g) :
    w221145 l (algebraMap (w722280 g) (w660187 g) F) =
      algebraMap (w722280 g) (w660187 g) (l.foldr (fun j G => w658798 j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (w895158 j) ih).trans (w831180 _ _)

theorem w541908 (l : List (Fin g)) {x : w660187 g} (hx : x ∈ w002207 g) :
    w221145 l x ∈ w002207 g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact w937747 j ih

theorem w019685 {a h : w660187 g} (ha : a ∈ w002207 g) (hh : h ∈ w002207 g)
    (w513829 : ∀ l, w425899 (w221145 l h) = 0) (l : List (Fin g)) : w425899 (w221145 l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (w371793 ha hh).trans (by rw [show w425899 h = 0 from w513829 [], mul_zero])
  | append_singleton l j ih =>
    have w954294 := w937747 j hh
    have hda := w937747 j ha
    rw [w547132, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w462081,
      w160719 (w541908 l (mul_mem ha w954294)) (w541908 l (mul_mem hh hda)),
      ih ha w954294 (fun l' => by rw [← w547132]; exact w513829 _), mul_comm h, ih hda hh w513829, add_zero]

theorem w588521 {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have w713276 : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (w713276 i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (w713276 i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have w624511 : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (w713276 i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, w624511]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end w439130.w611278
