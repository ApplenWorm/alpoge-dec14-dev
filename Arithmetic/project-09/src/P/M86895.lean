import P.M09754
import P.M57288

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580

namespace w525255

def w876644 (ρ : ℕ → ℕ) (c : v107705) : v107705 := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : v107705) : v107705 := c.map fun m => (m.1, t :: m.2)

def v122109 : v107705 := [(false, [])]

def v795985 (E : List v107705) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem w501525 {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : v107705) (z : ℕ → R) :
    (w876644 ρ c).val z = c.val (z ∘ ρ) := by
  simp [w876644, v107705.val, Function.comp_def]

theorem w853736 {R : Type} [CommRing R] (t : ℕ) (c : v107705) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, v107705.val]
  | cons m c ih =>
    simp only [pre, v107705.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem w887634 {R : Type} [CommRing R] (p q : v107705) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [v107705.val]

theorem v511997 {R : Type} [CommRing R] (z : ℕ → R) : v122109.val z = 1 := by
  simp [v122109, v107705.val]

theorem w244018 {R : Type} [CommRing R] (z : ℕ → R) : v107705.val z [(true, [])] = -1 := by
  simp [v107705.val]

theorem w806261 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : v107705) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [v107705.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem w134314 (c : v107705) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := w806261 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem w610320 (x y : ℕ → ℂ) (k : ℕ) : w392675 x y (2 * k) = x k := by
  unfold w392675; split_ifs with h
  · congr 1; omega
  · omega

theorem w329752 (x y : ℕ → ℂ) (k : ℕ) : w392675 x y (2 * k + 1) = y k := by
  unfold w392675; split_ifs with h
  · omega
  · congr 1; omega

theorem w874091 (u : ℕ → ℂ) : w392675 (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold w392675; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem w786952 (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : w392675 (σ ∘ x) (σ ∘ y) = σ ∘ w392675 x y := by
  funext j; unfold w392675; simp only [Function.comp]; split_ifs <;> rfl

theorem w316376 (z : ℕ → ℂ) : v795985 [] z := by simp [v795985]

theorem w915682 (c : v107705) (z : ℕ → ℂ) : v795985 [c] z ↔ c.val z = 0 := by simp [v795985]

theorem w860897 (c : v107705) (E : List v107705) (z : ℕ → ℂ) : v795985 (c :: E) z ↔ c.val z = 0 ∧ v795985 E z := by
  simp [v795985]

theorem w121681 (ρ : ℕ → ℕ) (E : List v107705) (z : ℕ → ℂ) : v795985 (E.map (w876644 ρ)) z ↔ v795985 E (z ∘ ρ) := by
  simp only [v795985, List.forall_mem_map, w501525]

theorem w345551 {β : Type} (l : List β) (g : β → List v107705) (z : ℕ → ℂ) :
    v795985 (l.flatMap g) z ↔ ∀ b ∈ l, v795985 (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem w663882 {ρ : α × ℕ → ℕ} {c : α → v107705} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => w876644 (fun j => ρ (a, j)) (c a) :=
  w823596.w686899.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (w823596.w686899.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem w051118 {ρ : α × ℕ → ℕ} {E : α → List v107705} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (w876644 fun j => ρ (a, j)) :=
  w823596.w686899.map hE (h := fun a c => w876644 (fun j => ρ (a, j)) c)
    (w663882 (ρ := fun p : (α × v107705) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem w776721 {t : ℕ} {c : α → v107705} (hc : Computable c) : Computable fun a => pre t (c a) :=
  w823596.w686899.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (w823596.w686899.v189870 (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end w525255

end w439130.w824234
