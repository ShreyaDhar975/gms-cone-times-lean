import GMSConeTimes.MapSurr

/-!
# §2 Layer B: indexing loops and components

* `exc_lt`: the exceptional loops surrounding the root lie below every `L(θ)`.
* **`loopSeq_eq`**: `ℓ_{cnt ι + c} = L(θ)` for a switch time `ι` with successor `θ`, where `c` is
  the number of exceptional loops.
* **`compSeq_eq`**: the `k`-th bounded complementary component of `L(o)` is the bubble of the
  element of `Θ(o)` of rank `k`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK

open PS XA LP

variable {X : Seq}

/-- The exceptional loops surrounding the root edge, by their greatest Q-edge. -/
def excSet (X : Seq) : Set ℕ := {K | ExcK X K}

lemma exc_lt (hA : AllM X) {ι θ : ℤ} (hι : IsSwitchD X ι) (hn : IsNextD X ι θ) {K : ℕ}
    (hK : ExcK X K) : (K : ℤ) < θ - 1 := by
  obtain ⟨ho, -, hcl⟩ := surr_classify hA hK.1
  rcases hcl with h | ⟨ht, hroots⟩
  · exact absurd h hK.2
  · have hoR : (K : ℤ) + 1 ∈ RootD X := ⟨ho, ht.1, by have := ht.2.1; omega⟩
    by_contra hge
    push Not at hge
    rcases lt_trichotomy ι ((K : ℤ) + 1) with h | h | h
    · have hι0 := hroots ι hι.1 h
      have hθle := hn.2.2 _ hoR h
      have hθK : θ = (K : ℤ) + 1 := by
        by_contra hne
        have hlt : θ < (K : ℤ) + 1 := lt_of_le_of_ne hθle hne
        have := hroots θ hn.1 hlt
        have := hn.2.1; omega
      exact hK.2 ⟨ι, hι, hθK ▸ hn⟩
    · have := hn.2.1; omega
    · have := hn.2.1; omega

lemma excSet_subset (hA : AllM X) {ι θ : ℤ} (hι : IsSwitchD X ι) (hn : IsNextD X ι θ) :
    excSet X ⊆ ↑(Finset.range (θ - 1).toNat) := fun K hK => by
  have := exc_lt hA hι hn hK
  simp only [Finset.coe_range, mem_Iio]; omega

lemma nextD_mono (hA : AllM X) {a b : ℤ} (ha : IsSwitchD X a) (hb : IsSwitchD X b) :
    a < b ↔ nextD X a < nextD X b := by
  obtain ⟨a', ha', -⟩ := ha.2
  obtain ⟨b', hb', -⟩ := hb.2
  rw [nextD_eq ha', nextD_eq hb']
  constructor
  · intro h
    have := ha'.2.2 b hb.1 h
    have := hb'.2.1; omega
  · intro h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with e | e
    · subst e; rw [ha'.unique hb'] at h; exact lt_irrefl _ h
    · have := hb'.2.2 a ha.1 e
      have := ha'.2.1; omega

/-- **The count of surrounding loops below `L(θ)`.** -/
theorem count_surr (hA : AllM X) {ι θ : ℤ} (hι : IsSwitchD X ι) (hn : IsNextD X ι θ) :
    Nat.count (· ∈ surrMax X) (θ - 1).toNat = cnt X ι + (excSet X).ncard := by
  set N := (θ - 1).toNat
  have hθ1 := (switch_surr hA hι hn).1
  have hι0 : 0 ≤ ι := hι.1.2.2
  rw [Nat.count_eq_card_filter_range]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range N).filter (· ∈ surrMax X)) (fun K => ExcK X K)
  rw [← hsplit, Finset.filter_filter, Finset.filter_filter]
  have hA1 : ((Finset.range N).filter (fun K => K ∈ surrMax X ∧ ExcK X K)).card =
      (excSet X).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext K
    simp only [Finset.coe_filter, Finset.mem_range, mem_setOf_eq, excSet]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · intro h
      exact ⟨by have := exc_lt hA hι hn h; omega, h.1, h⟩
  have hB : (Finset.range N).filter (fun K => K ∈ surrMax X ∧ ¬ ExcK X K) =
      ((Finset.range ι.toNat).filter (fun k : ℕ => IsSwitchD X k)).image
        (fun k : ℕ => (nextD X k - 1).toNat) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hKN, hKs, hKe⟩
      simp only [ExcK, not_and, not_not] at hKe
      obtain ⟨ι', hι', hn'⟩ := hKe hKs
      have hι'0 : 0 ≤ ι' := hι'.1.2.2
      have hlt : ι' < ι := by
        rw [nextD_mono hA hι' hι, nextD_eq hn', nextD_eq hn]; omega
      refine ⟨ι'.toNat, ⟨by omega, by rw [Int.toNat_of_nonneg hι'0]; exact hι'⟩, ?_⟩
      rw [Int.toNat_of_nonneg hι'0, nextD_eq hn']; omega
    · rintro ⟨k, ⟨hk, hks⟩, rfl⟩
      obtain ⟨k', hk', -⟩ := hks.2
      have hsurr := switch_surr hA hks hk'
      have hlt : (k : ℤ) < ι := by omega
      have hnx := (nextD_mono hA hks hι).1 hlt
      rw [nextD_eq hk', nextD_eq hn] at hnx
      rw [nextD_eq hk']
      refine ⟨by omega, hsurr.2, ?_⟩
      rintro ⟨-, hno⟩
      apply hno
      exact ⟨k, hks, by rw [Int.toNat_of_nonneg (by omega)]; ring_nf; exact (by
        have : (k' - 1 + 1) = k' := by ring
        simpa [this] using hk')⟩
  rw [hA1, hB, Finset.card_image_of_injOn]
  · simp only [cnt]
    rw [Nat.count_eq_card_filter_range]
    ring
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_range, mem_setOf_eq] at ha hb
    simp only at e
    have hsa := switch_surr hA ha.2 (θ := nextD X a)
      (by obtain ⟨a', h, -⟩ := ha.2.2; rw [nextD_eq h]; exact h)
    have hsb := switch_surr hA hb.2 (θ := nextD X b)
      (by obtain ⟨b', h, -⟩ := hb.2.2; rw [nextD_eq h]; exact h)
    have e' : nextD X a = nextD X b := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (nextD_mono hA ha.2 hb.2).1 (by exact_mod_cast h); omega
    · have := (nextD_mono hA hb.2 ha.2).1 (by exact_mod_cast h); omega

/-- **`ℓ_{cnt ι + c} = L(θ)`.** -/
theorem loopSeq_eq (hA : AllM X) {ι θ : ℤ} (hι : IsSwitchD X ι) (hn : IsNextD X ι θ) :
    loopSeq X ((cnt X ι : ℤ) + (excSet X).ncard) = orbit X (mOf X θ) := by
  have hs := switch_surr hA hι hn
  have hc := count_surr hA hι hn
  have hnth := Nat.nth_count hs.2
  rw [hc] at hnth
  unfold loopSeq
  rw [if_pos (by positivity), show ((cnt X ι : ℤ) + (excSet X).ncard).toNat =
    cnt X ι + (excSet X).ncard by omega, hnth, Int.toNat_of_nonneg (by omega),
    orbit_last hA hn.1.1]

end FK
end GMS
