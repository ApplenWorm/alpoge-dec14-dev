import P.M86895

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable

namespace w525255

def w401581 (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def w216103 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def w548624 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def w762898 (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def w750732 : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def w163779 (E : List v107705) (e : ℕ) : List v107705 := E.map fun c => pre (w762898 e) (w876644 (w548624 e) c)

def w511669 (l : List ℕ) : v107705 := (l.map fun e => (false, [1, w762898 e])) ++ [(true, [])]

theorem w231015 (x y : ℕ → ℂ) : w392675 x y 1 = y 0 := w329752 x y 0

theorem w576895 (v : ℕ → ℕ) (x y : ℕ → ℂ) : w392675 x y ∘ w401581 v = w392675 (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : w401581 v (2 * k) = 2 * v k := by simp only [w401581, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w610320]
  · have h : w401581 v (2 * k + 1) = 2 * k + 1 := by simp only [w401581]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w329752]

theorem w448936 (e : ℕ) (x y : ℕ → ℂ) : w392675 x y ∘ w216103 e = w392675 x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : w216103 e (2 * k) = 2 * k := by simp only [w216103]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w610320]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : w216103 e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [w216103, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w329752]

theorem w170035 (e : ℕ) (x y : ℕ → ℂ) :
    w392675 x y ∘ w548624 e = w392675 x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : w548624 e (2 * k) = 2 * k := by simp only [w548624]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w610320]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : w548624 e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [w548624, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w329752]

theorem w866052 (e : ℕ) (x y : ℕ → ℂ) : w392675 x y (w762898 e) = y (1 + Nat.pair e 0) := w329752 _ _ _

theorem w698762 (x y w : ℕ → ℂ) : w392675 x (w392675 y w) ∘ w750732 = w392675 (w392675 x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : w750732 (2 * (2 * i)) = 2 * i := by simp only [w750732]; split_ifs <;> omega
      simp only [Function.comp_apply, h, w610320]
    · have h : w750732 (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [w750732]; split_ifs <;> omega
      simp only [Function.comp_apply, h, w610320, w329752]
  · have h : w750732 (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [w750732]; split_ifs <;> omega
    simp only [Function.comp_apply, h, w329752]

theorem w315254 (E : List v107705) (e : ℕ) (z : ℕ → ℂ) :
    v795985 (w163779 E e) z ↔ ∀ c ∈ E, z (w762898 e) * c.val (z ∘ w548624 e) = 0 := by
  simp only [v795985, w163779, List.forall_mem_map, w853736, w501525]

theorem w317205 (l : List ℕ) (z : ℕ → ℂ) :
    (w511669 l).val z = z 1 * (l.map fun e => z (w762898 e)).sum - 1 := by
  induction l with
  | nil => simp [w511669, v107705.val]
  | cons e l ih =>
    simp only [w511669, v107705.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem w178688 {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem w650567 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : v750849 R)
    (h : ∀ a x, R a x ↔ S a x) : v750849 S := by
  obtain ⟨E, hE, w120792⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (w120792 a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem w067663 {v : γ × ℕ → ℕ} (w573381 : Computable v) :
    Computable fun p : γ × ℕ => w401581 (fun i => v (p.1, i)) p.2 := by
  simp only [w401581]
  exact w823596.w686899.v947633 (w823596.w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem w510332 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => w216103 (k p.1) p.2 := by
  simp only [w216103]
  exact w823596.w686899.v947633 (w823596.w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem w731548 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => w548624 (k p.1) p.2 := by
  simp only [w548624]
  exact w823596.w686899.v947633 (w823596.w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem w191533 : Computable fun p : γ × ℕ => w750732 p.2 := by
  simp only [w750732]
  exact w823596.w686899.v947633 (w823596.w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop)
    (w823596.w686899.v947633 (w823596.w686899.w432057 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end w525255

end w439130.w824234
