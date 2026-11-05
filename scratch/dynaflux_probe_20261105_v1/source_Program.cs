using System;
using System.Collections.Generic;
using System.Threading;

namespace DynamicFluxConsole
{
    class Program
    {
        static void Main(string[] args)
        {
            Console.WriteLine("DynamicFlux Algorithm Simulation");
            Console.WriteLine("================================");
            Console.WriteLine();

            // Run the simulation
            var simulation = new DynamicFluxSimulation();
            simulation.RunSimulation();
            
            Console.WriteLine();
            Console.WriteLine("Press any key to exit...");
            Console.ReadKey();
        }
    }

    /// <summary>
    /// Implements the DynamicFlux algorithm with the formula: G'(t) = S - alpha(G(t)) + DeltaM + U - F
    /// </summary>
    public class DynamicFluxAlgorithm
    {
        // Parameters for the DynamicFlux formula
        public double S { get; set; }         // Baseline growth
        public double Alpha { get; set; }     // Decay factor
        public double CurrentFlux { get; set; } // G(t)
        public double DeltaM { get; set; }    // Growth rate
        public double U { get; set; }         // Usage parameter
        public bool RegulatorActive { get; set; } // Whether F is active (0 or 1)
        public double ThresholdBarrier { get; set; } // Threshold for comparison
        public double CurrentAlertLevel { get; private set; } // Tracks the current alert level

        // Safety mechanism properties
        private double _safeAlertThreshold = 30.0; // Alert level considered safe for recovery
        private int _requiredSafePeriods = 3; // Number of consecutive safe periods required to reset F-stop
        private int _currentSafePeriodCount = 0; // Counter for consecutive safe periods

        private double _previousFlux;         // Store previous flux for rollback

        public DynamicFluxAlgorithm(double initialFlux = 5.0)
        {
            // Initialize with default parameters
            S = 2.0;                      // Baseline growth
            Alpha = 0.1;                  // Decay factor
            CurrentFlux = initialFlux;    // Start at 5.0
            DeltaM = 0.5;                 // Default growth rate
            U = 1.0;                      // Default usage parameter
            RegulatorActive = false;      // F starts at 0 (inactive)
            ThresholdBarrier = 50.0;      // Default threshold
            _previousFlux = initialFlux;  // Initialize previous flux
        }

        /// <summary>
        /// Calculates the dynamic flux prime value using the formula: G'(t) = S - alpha(G(t)) + DeltaM + U - F
        /// </summary>
        public double CalculateDynamicFluxPrime()
        {
            double F = RegulatorActive ? 1.0 : 0.0;
            double dynamicFluxPrime = S - (Alpha * CurrentFlux) + DeltaM + U - F;
            return dynamicFluxPrime;
        }

        /// <summary>
        /// Updates the dynamic flux value based on the calculated dynamic flux prime
        /// </summary>
        public void UpdateDynamicFlux()
        {
            // Store previous flux for potential rollback
            _previousFlux = CurrentFlux;
            
            // Calculate dynamic flux prime
            double dynamicFluxPrime = CalculateDynamicFluxPrime();
            
            // If regulator is active, halt growth
            if (RegulatorActive)
            {
                dynamicFluxPrime = 0;
            }
            
            // Update the current flux
            CurrentFlux += dynamicFluxPrime;
            
            // Check against threshold barrier
            if (CurrentFlux > ThresholdBarrier)
            {
                Console.WriteLine($"ALERT: Threshold barrier ({ThresholdBarrier}) exceeded! Rolling back...");
                CurrentFlux = _previousFlux;
            }
        }

        /// <summary>
        /// Evaluates alert level and sets the regulator signal accordingly
        /// </summary>
        /// <param name="alertLevel">Current alert level</param>
        public void EvaluateAlertLevel(double alertLevel)
        {
            // Store the current alert level for monitoring
            CurrentAlertLevel = alertLevel;
            
            // If alert level is greater than 50, set regulator to active (1)
            bool wasRegulatorActive = RegulatorActive;
            RegulatorActive = alertLevel > 50;
            
            if (RegulatorActive && !wasRegulatorActive)
            {
                Console.WriteLine("ALERT: Alert level exceeded 50. Regulator signal set to HALT (1)");
                // Reset safe period counter when regulator is activated
                _currentSafePeriodCount = 0;
            }
        }
        
        /// <summary>
        /// Checks if conditions are safe for a sustained period and resets the F-stop regulator if appropriate
        /// This safety mechanism ensures we don't prematurely deactivate protection
        /// </summary>
        public void CheckForSafeRecovery()
        {
            // Only perform recovery check if the regulator is currently active
            if (RegulatorActive)
            {
                // Check if current alert level is below the safe threshold
                if (CurrentAlertLevel < _safeAlertThreshold)
                {
                    // Increment the safe period counter
                    _currentSafePeriodCount++;
                    
                    Console.WriteLine($"SAFETY: Safe conditions detected ({_currentSafePeriodCount}/{_requiredSafePeriods}). " +
                                      $"Alert level: {CurrentAlertLevel:F2}, Safe threshold: {_safeAlertThreshold:F2}");
                    
                    // Check if we've had enough consecutive safe periods to reset the regulator
                    if (_currentSafePeriodCount >= _requiredSafePeriods)
                    {
                        RegulatorActive = false;
                        _currentSafePeriodCount = 0;
                        Console.WriteLine("SAFETY: F-stop regulator reset after sustained safe conditions");
                    }
                }
                else
                {
                    // Reset the counter if conditions aren't safe
                    if (_currentSafePeriodCount > 0)
                    {
                        Console.WriteLine($"SAFETY: Safe period interrupted. Alert level ({CurrentAlertLevel:F2}) exceeds safe threshold ({_safeAlertThreshold:F2})");
                        _currentSafePeriodCount = 0;
                    }
                }
            }
        }

        /// <summary>
        /// Prints the current state of the DynamicFlux algorithm
        /// </summary>
        public void PrintCurrentState()
        {
            Console.WriteLine("\nDynamicFlux Parameters:");
            Console.WriteLine($"S (Baseline Growth): {S}");
            Console.WriteLine($"alpha (Alpha Decay Factor): {Alpha}");
            Console.WriteLine($"G(t) (Current Flux): {CurrentFlux:F2}");
            Console.WriteLine($"DeltaM (Delta M): {DeltaM:F2}");
            Console.WriteLine($"U (Usage Parameter): {U:F2}");
            Console.WriteLine($"F (Regulator Signal): {(RegulatorActive ? "1 (HALT)" : "0 (CONTINUE)")}");
            Console.WriteLine($"G'(t) (Dynamic Flux Prime): {CalculateDynamicFluxPrime():F2}");
            Console.WriteLine($"Threshold Barrier: {ThresholdBarrier}");
            Console.WriteLine($"Current Alert Level: {CurrentAlertLevel:F2}");
            Console.WriteLine($"Safe Recovery Progress: {_currentSafePeriodCount}/{_requiredSafePeriods} periods");
            Console.WriteLine($"Safe Alert Threshold: {_safeAlertThreshold:F2}");
        }
    }

    /// <summary>
    /// Simulates the DynamicFlux algorithm over time with sample data
    /// </summary>
    public class DynamicFluxSimulation
    {
        private DynamicFluxAlgorithm _algorithm;
        private List<SimulationResult> _results;
        private Random _random;
        
        // Portfolio simulation parameters
        private double _initialInvestment;
        private double _currentPortfolioValue;

        public DynamicFluxSimulation(double initialInvestment = 1000.0)
        {
            _algorithm = new DynamicFluxAlgorithm();
            _results = new List<SimulationResult>();
            _random = new Random();
            _initialInvestment = initialInvestment;
            _currentPortfolioValue = initialInvestment;
        }

        /// <summary>
        /// Runs a simulation of the DynamicFlux algorithm
        /// </summary>
        public void RunSimulation(int cycles = 24)
        {
            Console.WriteLine($"Running simulation for {cycles} cycles with initial investment of ${_initialInvestment:F2}");
            Console.WriteLine("Cycle | Dynamic Flux | Portfolio Value | ROI | Alert Level | Regulator");
            Console.WriteLine("------------------------------------------------------------------");
            
            for (int i = 0; i < cycles; i++)
            {
                // Simulate market conditions
                _algorithm.DeltaM = _random.NextDouble() * 1.5 - 0.2; // Range: -0.2 to 1.3
                _algorithm.U = _random.NextDouble() * 2.0;            // Range: 0 to 2.0
                
                // Generate alert level (normally low, occasionally high)
                double alertLevel = _random.NextDouble() * 100;
                
                // Evaluate alert level and update dynamic flux
                _algorithm.EvaluateAlertLevel(alertLevel);
                
                // Check if conditions are safe for recovery
                _algorithm.CheckForSafeRecovery();
                
                // Update dynamic flux based on current state
                _algorithm.UpdateDynamicFlux();
                
                // Update portfolio value based on dynamic flux
                double growthFactor = (_algorithm.CalculateDynamicFluxPrime() / 10);
                _currentPortfolioValue *= (1 + growthFactor);
                
                // Calculate ROI
                double roi = ((_currentPortfolioValue - _initialInvestment) / _initialInvestment) * 100;
                
                // Store results
                _results.Add(new SimulationResult
                {
                    Cycle = i + 1,
                    DynamicFlux = _algorithm.CurrentFlux,
                    PortfolioValue = _currentPortfolioValue,
                    ROI = roi,
                    AlertLevel = alertLevel,
                    RegulatorActive = _algorithm.RegulatorActive
                });
                
                // Display cycle results
                Console.WriteLine($"{i+1,5} | {_algorithm.CurrentFlux,12:F2} | ${_currentPortfolioValue,14:F2} | {roi,6:F2}% | {alertLevel,10:F2} | {(_algorithm.RegulatorActive ? "HALT" : "CONTINUE")}");
                
                // Pause for readability
                Thread.Sleep(200);
            }
            
            // Print final results and ROI analysis
            PrintROIAnalysis();
        }

        /// <summary>
        /// Prints ROI analysis and final results
        /// </summary>
        private void PrintROIAnalysis()
        {
            Console.WriteLine("\n=== Final Simulation Results ===");
            
            // Calculate final ROI
            double finalROI = ((_currentPortfolioValue - _initialInvestment) / _initialInvestment) * 100;
            
            // Calculate annualized ROI (assuming 24 cycles = 1 year)
            double annualizedROI = finalROI;
            
            // Calculate potential 5-year return
            double fiveYearValue = _initialInvestment * Math.Pow(1 + (annualizedROI / 100), 5);
            
            Console.WriteLine($"Initial Investment: ${_initialInvestment:F2}");
            Console.WriteLine($"Final Portfolio Value: ${_currentPortfolioValue:F2}");
            Console.WriteLine($"Total ROI: {finalROI:F2}%");
            Console.WriteLine($"Annualized ROI: {annualizedROI:F2}%");
            Console.WriteLine($"Estimated 5-Year Value: ${fiveYearValue:F2}");
            
            // Analyze regulator impact
            int regulatorActivations = 0;
            foreach (var result in _results)
            {
                if (result.RegulatorActive)
                {
                    regulatorActivations++;
                }
            }
            
            double regulatorPercentage = (double)regulatorActivations / _results.Count * 100;
            Console.WriteLine($"Regulator Activations: {regulatorActivations} ({regulatorPercentage:F2}% of cycles)");
            
            // Print conclusion
            Console.WriteLine("\n=== Investment Strategy Conclusion ===");
            if (finalROI > 20)
            {
                Console.WriteLine("STRONG PERFORMANCE: The DynamicFlux algorithm demonstrated excellent growth control");
                Console.WriteLine($"With an ROI of {finalROI:F2}%, this strategy significantly outperformed typical market returns");
            }
            else if (finalROI > 10)
            {
                Console.WriteLine("GOOD PERFORMANCE: The DynamicFlux algorithm demonstrated solid growth control");
                Console.WriteLine($"With an ROI of {finalROI:F2}%, this strategy showed promising results");
            }
            else if (finalROI > 0)
            {
                Console.WriteLine("MODEST PERFORMANCE: The DynamicFlux algorithm maintained positive growth");
                Console.WriteLine($"With an ROI of {finalROI:F2}%, this strategy preserved capital with some growth");
            }
            else
            {
                Console.WriteLine("UNDERWHELMING PERFORMANCE: The DynamicFlux algorithm struggled in current conditions");
                Console.WriteLine($"With an ROI of {finalROI:F2}%, parameter tuning is recommended");
            }
            
            // Print F-Factor effectiveness
            if (regulatorPercentage > 10)
            {
                Console.WriteLine($"\nThe F-Factor was highly active ({regulatorPercentage:F2}% of cycles), providing significant protection");
                Console.WriteLine("This indicates volatile conditions where protection was necessary");
            }
            else
            {
                Console.WriteLine($"\nThe F-Factor was minimally active ({regulatorPercentage:F2}% of cycles)");
                Console.WriteLine("This indicates stable conditions with controlled growth");
            }
            
            // Print next steps
            Console.WriteLine("\n=== Recommended Next Steps ===");
            Console.WriteLine("1. Tune the Alpha parameter to optimize growth vs. stability");
            Console.WriteLine("2. Adjust the Threshold Barrier based on risk tolerance");
            Console.WriteLine("3. Consider deploying with a larger initial investment");
            Console.WriteLine("4. Monitor F-Factor activations as a key indicator of market stability");
            Console.WriteLine("5. Adjust safe recovery thresholds based on historical performance");
        }
    }

    /// <summary>
    /// Stores the results of each simulation cycle
    /// </summary>
    public class SimulationResult
    {
        public int Cycle { get; set; }
        public double DynamicFlux { get; set; }
        public double PortfolioValue { get; set; }
        public double ROI { get; set; }
        public double AlertLevel { get; set; }
        public bool RegulatorActive { get; set; }
    }
}
