import P.M78077

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem v895175.w758913 {p : ℕ} (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.w579066 g ≤ S.w579066 h :=
  not_lt.1 fun c => absurd H (not_le.2 (v895175.w101069 S d c))

theorem w312799 {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = n746359 w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem w571666 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = n746359 w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem w612662 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : v895175 2 K F D) (hm : ¬ w492574 u S) {i : Fin 4}
    (hi : S.w579066 (u i) = n746359 S.w579066 u) (d : S.Dir) : S.w d (u i) = n746359 (S.w d) u := by
  refine w312799.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.w579066 (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.w579066 (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact w312799.1 hi j
  have h1 : S.w579066 (algebraMap K F c) ≤ 1 := by
    simpa using S.w579066.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [w159508 (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.w342915] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using v895175.w101069 S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem w280684.w727026 {u : Fin 4 → F} {B : Set F} (C : w280684 D B fun δ q => w606219 D δ q u) (s : w897359 D u)
    (hB : v929462 u ⊆ B) : ∃ x, w492574 u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := w571666 (C.S C.root).w579066 u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.w946033 (fun x => (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u) (fun e e' he hx => w312799.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (w467370 (by norm_num) (List.mem_append_left _ (w009693 D _ u j))
      (List.mem_append_left _ (w009693 D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact v895175.w758913 _ _ (this.1 (w312799.1 (w612662 s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (w312799.1 (w612662 s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.w727026
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem w280684.v375454 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (w076362 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ w875373 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.w336717 x → P ⟨x, d⟩ → k ∣ w875373 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (w076362 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : w875373 ((C.S y).w d' g) = -w875373 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => w875373 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.w336717 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end w439130.w559789
