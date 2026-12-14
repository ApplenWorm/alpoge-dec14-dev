import P.M99403
set_option autoImplicit false

namespace w341306.w618655
open MvPolynomial
namespace w534748
variable {ι κ K L : Type} [Field K] [Field L] (φ : K →+* L) {b c p : ℕ} {y : ι → K}

theorem ev (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem w707046 (u : Fin p → K) (v : Fin p → Fin p → K) : v511422 (φ ∘ u) (fun a i => φ (v a i)) = φ (v511422 u v) := by
  rw [v511422, v511422, RingHom.map_det]
  congr 1
  ext a i
  exact (map_div₀ φ _ _).symm

theorem w774495 (s ξ : K) (τ u : Fin p → K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) : w641148 (φ s) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (w641148 s τ u ξ k) := by
  rcases k with (_ | k) | _ | k | k <;> simp [w641148]

theorem w802353 (u : K) (τ : ι → K) : (fun o : Option ι => o.elim (φ u) (φ ∘ τ)) = φ ∘ fun o : Option ι => o.elim u τ :=
  _root_.funext fun o => by cases o <;> rfl

variable [Fintype ι]

theorem w117370 {t : L} (h : Val b (φ ∘ y) t) : ∃ s, φ s = t := h.elim fun P q => ⟨_, (ev φ y P).symm.trans q.2⟩

theorem val {t : K} : Val b (φ ∘ y) (φ t) ↔ Val b y t := exists_congr fun P => and_congr_right' (by rw [ev, φ.injective.eq_iff])

theorem w447429 {t : L} (h : w787591 b (φ ∘ y) t) : ∃ s, φ s = t := by
  obtain ⟨s, n, u, v⟩ := h
  obtain ⟨s, rfl⟩ := w117370 φ u
  obtain ⟨r, e⟩ := w117370 φ v
  exact ⟨r / s, by rw [map_div₀, e, mul_div_cancel_left₀ _ n]⟩

theorem w972899 {t : K} : w787591 b (φ ∘ y) (φ t) ↔ w787591 b y t := by
  refine ⟨fun ⟨s, n, u, v⟩ => ?_, fun ⟨s, n, u, v⟩ => ⟨φ s, (map_ne_zero φ).2 n, (val φ).2 u, by rw [← map_mul]; exact (val φ).2 v⟩⟩
  obtain ⟨r, rfl⟩ := w117370 φ u
  exact ⟨r, (map_ne_zero φ).1 n, (val φ).1 u, (val φ).1 (by rw [map_mul]; exact v)⟩

theorem v784864 (t : K) : w851393 b (φ ∘ y) (φ t) ↔ w851393 b y t := by
  have s : ∀ a : Fin b → K, ∑ k, φ (a k) * φ t ^ (k : ℕ) = 0 ↔ ∑ k, a k * t ^ (k : ℕ) = 0 := fun a => by
    simp only [← map_pow, ← map_mul, ← map_sum, map_eq_zero]
  refine ⟨fun ⟨a, n, u, v⟩ => ?_, fun ⟨a, n, u, v⟩ => ⟨fun k => φ (a k), fun z => n (_root_.funext fun k => (map_eq_zero φ).1 (congrFun z k)),
    fun k => (val φ).2 (u k), (s a).2 v⟩⟩
  choose r hr using fun k => w117370 φ (u k)
  obtain rfl : (fun k => φ (r k)) = a := _root_.funext hr
  exact ⟨r, fun z => n (_root_.funext fun k => (congrArg φ (congrFun z k)).trans (map_zero φ)), fun k => (val φ).1 (u k), (s r).1 v⟩

theorem w187008 : v810589 b (φ ∘ y) ↔ v810589 b y := forall_congr' fun P => by rw [ev, map_eq_zero]

theorem w640062 {u : K} {v : ι → L} (h : v375591 b (φ ∘ y) (φ u) v) (a : ι) : ∃ s, φ s = v a := by
  obtain ⟨R, -, -, n, e⟩ := h
  have e := e a
  rw [w802353, ev] at n
  rw [w802353, ev, ev] at e
  exact ⟨_, (map_div₀ φ _ _).trans ((div_eq_iff n).2 ((map_neg φ _).trans (neg_eq_of_add_eq_zero_right e)))⟩

theorem v485831 {u : K} {v : ι → K} : v375591 b (φ ∘ y) (φ u) (fun a => φ (v a)) ↔ v375591 b y u v := exists_congr fun R => by
  rw [w802353]
  simp only [ev, ← map_mul, ← map_add, map_eq_zero, map_ne_zero]

theorem w511153 {y' : ι → L} {h h' : Fin c → κ → K} {H H' : Fin c → κ → L} (e0 : ∀ i, y' i = φ (y i)) (e1 : ∀ j k, H j k = φ (h j k)) (e2 : ∀ j k, H' j k = φ (h' j k)) :
    w310941 b y' H H' ↔ w310941 b y h h' := by
  refine forall_congr' fun k => exists_congr fun N => and_congr_right' (and_congr_right' ?_)
  have e : Sum.elim y' (Sum.elim (fun j => H j (k j)) fun j => H' j (k j)) = φ ∘ Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j)) :=
    _root_.funext fun s => by rcases s with s | s | s; exacts [e0 s, e1 s _, e2 s _]
  have s : ∀ Q : Fin c → K, (N : L) = ∑ j, H j (k j) * φ (Q j) ↔ (N : K) = ∑ j, h j (k j) * Q j := fun Q => by
    rw [← φ.injective.eq_iff, map_natCast, map_sum]
    simp only [e1, map_mul]
  rw [e]
  refine ⟨fun ⟨Q, u, v⟩ => ?_, fun ⟨Q, u, v⟩ => ⟨fun j => φ (Q j), fun j => (val φ).2 (u j), (s Q).2 v⟩⟩
  choose r hr using fun j => w117370 φ (u j)
  obtain rfl : (fun j => φ (r j)) = Q := _root_.funext hr
  exact ⟨r, fun j => (val φ).1 (u j), (s r).1 v⟩

end w534748
open w534748

theorem w732741 : v518328 := by
  intro ι K L _ _ _ φ E b p y
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have w271445 : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), v511422 (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ v511422 u v ≠ 0 := fun u v => by rw [w707046, z]
  have e1 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f : K) (i : Option (Fin p)),
      v511422 (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f / i.elim 1 (φ ∘ τ) = φ (v511422 u v ^ m / f / i.elim 1 τ) := fun u τ v m f i => by
    rw [w707046]
    cases i <;> simp
  have e2 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f ξ : K) k,
      w641148 ((v511422 (φ ∘ u) (fun a i => φ (v a i)) * φ ξ) ^ m / φ f) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (w641148 ((v511422 u v * ξ) ^ m / f) τ u ξ k) := fun u τ v m f ξ k => by
    rw [w707046, ← map_mul, ← map_pow, ← map_div₀, w774495]
  have w694113 : ∀ (ξ : K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)),
      Sum.elim (fun _ => 0) (fun _ => (φ ξ)⁻¹) k = φ (Sum.elim (fun _ => 0) (fun _ => ξ⁻¹) k) := fun ξ k => by cases k <;> simp
  refine ⟨v784864 φ, fun τ' => ⟨fun ⟨c, lc, m, lm, u', v', w005195, f', h1, h2, h3, h4, h5, w911673, h7⟩ => ?_, ?_⟩⟩
  · choose τ hτ using fun a => w447429 φ (h4 a).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    obtain ⟨f, rfl⟩ := w447429 φ h3
    choose ξ hξ using fun j => w447429 φ (h5 j).2.2.1
    obtain rfl : (fun j => φ (ξ j)) = w005195 := _root_.funext hξ
    choose u hu using fun j i => w447429 φ ((h5 j).2.2.2 i).1
    obtain rfl : (fun j => φ ∘ u j) = u' := _root_.funext fun j => _root_.funext (hu j)
    choose v w573381 using fun j a i => w640062 φ (u := u j i) ((h5 j).2.2.2 i).2 a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := _root_.funext fun j => _root_.funext fun a => _root_.funext (w573381 j a)
    exact ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, (w187008 φ).1 h1, z.1 h2, (w972899 φ).1 h3, fun a => ⟨z.1 (h4 a).1, (w972899 φ).1 (h4 a).2⟩,
      fun j => ⟨z.1 (h5 j).1, (w271445 _ _).1 (h5 j).2.1, (w972899 φ).1 (h5 j).2.2.1, fun i => ⟨(w972899 φ).1 ((h5 j).2.2.2 i).1, (v485831 φ).1 ((h5 j).2.2.2 i).2⟩⟩,
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).1 w911673,
      (w511153 φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => w694113 (ξ j)).1 h7⟩
  · rintro ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, h1, h2, h3, h4, h5, w911673, h7⟩
    exact ⟨c, lc, m, lm, fun j => φ ∘ u j, fun j a i => φ (v j a i), fun j => φ (ξ j), φ f, (w187008 φ).2 h1, z.2 h2, (w972899 φ).2 h3,
      fun a => ⟨z.2 (h4 a).1, (w972899 φ).2 (h4 a).2⟩,
      fun j => ⟨z.2 (h5 j).1, (w271445 _ _).2 (h5 j).2.1, (w972899 φ).2 (h5 j).2.2.1, fun i => ⟨(w972899 φ).2 ((h5 j).2.2.2 i).1, (v485831 φ).2 ((h5 j).2.2.2 i).2⟩⟩,
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).2 w911673,
      (w511153 φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => w694113 (ξ j)).2 h7⟩

end w341306.w618655
